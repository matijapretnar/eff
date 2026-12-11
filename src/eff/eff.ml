open Utils

let usage = "Usage: eff [option] ... [file] ..."

(* A list of files to be loaded and run. *)
type use_file = Run of string | Load of string

let file_queue = ref []
let enqueue_file filename = file_queue := filename :: !file_queue

(* Command-line options *)
let count_rules = ref false

let options =
  Arg.align
    [
      ( "--no-stdlib",
        Arg.Clear Config.use_stdlib,
        " Do not load the standard library" );
      ( "--wrapper",
        Arg.String (fun str -> Config.wrapper := Some [ str ]),
        "<program> Specify a command-line wrapper to be used (such as rlwrap \
         or ledit)" );
      ( "--no-wrapper",
        Arg.Unit (fun () -> Config.wrapper := None),
        " Do not use a command-line wrapper" );
      ( "--no-header",
        Arg.Clear Config.include_header_open,
        " Do not include open OcamlHeader in generated files" );
      ( "--compile-ocaml-handlers",
        Arg.Unit (fun () -> Config.backend := Handlers),
        " Compile the Eff code into OCaml 5 handlers (sent to standard output)"
      );
      ( "--compile-plain-ocaml",
        Arg.Unit (fun () -> Config.backend := Ocaml),
        " Compile the Eff code into plain OCaml (sent to standard output)" );
      ( "--output-dot",
        Arg.Unit (fun () -> Config.backend := Dot),
        " Output constraint graphs for toplevel terms (sent to standard output \
         in .dot format)" );
      ("--profile", Arg.Set Config.profiling, " Print out profiling information");
      ( "--no-opts",
        Arg.Clear Config.enable_optimization,
        " Disable optimizations" );
      ( "--disable",
        Arg.String
          (fun name ->
            let rules =
              match List.assoc_opt name Config.rule_groups with
              | Some rules -> rules
              | None -> (
                  match
                    List.find_opt
                      (fun rule -> Config.rule_name rule = name)
                      Config.rules
                  with
                  | Some rule -> [ rule ]
                  | None ->
                      raise
                        (Arg.Bad
                           (Printf.sprintf
                              "unknown rule or group %s, expected a rule that \
                               --count-rules lists or a group: %s"
                              name
                              (String.concat ", "
                                 (List.map fst Config.rule_groups)))))
            in
            Config.disabled_rules := rules @ !Config.disabled_rules),
        "<name> Disable an optimisation rule that --count-rules lists, or a \
         group of rules, one of: "
        ^ String.concat ", " (List.map fst Config.rule_groups) );
      ( "--count-rules",
        Arg.Set count_rules,
        " Print to standard error how many times each optimisation rule \
         applied, outside the standard library" );
      ("--ascii", Arg.Set Config.ascii, " Use ASCII output");
      ( "-v",
        Arg.Unit
          (fun () ->
            print_endline ("eff " ^ Config.version ^ "(" ^ Sys.os_type ^ ")");
            exit 0),
        " Print version information and exit" );
      ( "-l",
        Arg.String (fun str -> enqueue_file (Load str)),
        "<file> Load <file> into the initial environment" );
      ("-V", Arg.Set_int Config.verbosity, "<n> Set printing verbosity to <n>");
      ( "--no-simplify",
        Arg.Clear Config.simplify_coercions,
        " Disable simplification of coercions" );
    ]

(* Treat anonymous arguments as files to be run. *)
let anonymous filename =
  enqueue_file (Run filename);
  Config.interactive_shell := false

let run_under_wrapper wrapper args =
  let n = Array.length args + 2 in
  let args_with_wrapper = Array.make n "" in
  args_with_wrapper.(0) <- wrapper;
  Array.blit args 0 args_with_wrapper 1 (n - 2);
  args_with_wrapper.(n - 1) <- "--no-wrapper";
  Unix.execvp wrapper args_with_wrapper

let read_toplevel () =
  let has_semisemi str =
    let in_quote = ref false in
    let last_backslash = ref false in
    let last_semi = ref false in
    let semisemi = ref false in
    let i = ref 0 in
    while !i < String.length str && not !semisemi do
      (match (str.[!i], !last_backslash, !in_quote, !last_semi) with
      | '\\', b, _, _ ->
          last_backslash := not b;
          last_semi := false
      | '"', false, b, _ ->
          in_quote := not b;
          last_backslash := false;
          last_semi := false
      | ';', false, false, b ->
          semisemi := b;
          last_semi := true
      | _, _, _, _ ->
          last_backslash := false;
          last_semi := false);
      incr i
    done;
    if !semisemi then Some (String.sub str 0 !i) else None
  in
  let rec read_more prompt acc =
    match has_semisemi acc with
    | Some acc -> acc
    | None ->
        print_string prompt;
        let str = read_line () in
        read_more "  " (acc ^ "\n" ^ str)
  in
  let str = read_more "# " "" in
  str ^ "\n"

(* Interactive toplevel *)
let toplevel execute_source state =
  let eof =
    match Sys.os_type with
    | "Unix" | "Cygwin" -> "Ctrl-D"
    | "Win32" -> "Ctrl-Z"
    | _ -> "EOF"
  in
  Format.fprintf !Config.output_formatter "eff %s@." Config.version;
  Format.fprintf !Config.output_formatter
    "[Type %s to exit or #help;; for help.]@." eof;
  let state = ref state in
  try
    while true do
      let source = read_toplevel () in
      try state := execute_source source !state with
      | Error.Error err -> Error.print err
      | Sys.Break -> prerr_endline "Interrupted."
    done;
    !state
  with End_of_file -> !state

(* Main program *)
let print_rule_counts () =
  List.iter
    (fun (rule, n) -> Printf.eprintf "%s\t%d\n" rule n)
    (Config.rule_counts ())

let main =
  (* Parse the arguments. *)
  Arg.parse options anonymous usage;
  Printexc.record_backtrace true;
  Sys.catch_break true;
  (* Attemp to wrap yourself with a line-editing wrapper. *)
  (if !Config.interactive_shell then
     match !Config.wrapper with
     | None -> ()
     | Some lst ->
         List.iter
           (fun wrapper ->
             try run_under_wrapper wrapper Sys.argv
             with Unix.Unix_error _ -> ())
           lst);
  (* Files were listed in the wrong order, so we reverse them *)
  file_queue := List.rev !file_queue;
  try
    let (module Backend : Language.Backend.S) =
      match !Config.backend with
      | Config.Runtime -> (module Runtime.Backend)
      | Config.Handlers -> (module OcamlHandlers.Backend)
      | Config.Ocaml -> (module PlainOCaml.Backend)
      | Config.Dot -> (module Dot.Backend)
    in
    let (module Shell) =
      (module Loader.Shell.Make (Backend) : Loader.Shell.Shell)
    in
    (* Run and load all the specified files. *)
    let execute_file env = function
      | Run filename -> Shell.execute_file filename env
      | Load filename -> Shell.load_file filename env
    in
    let state = Shell.initialize () in
    let state =
      (* Load the standard library. *)
      if !Config.use_stdlib then
        let stdlib =
          match !Config.backend with
          | Config.Runtime | Config.Ocaml | Config.Dot ->
              Loader.Stdlib_eff.source
          | Config.Handlers -> OcamlHandlers.stdlib
        in
        Shell.load_source stdlib state
      else state
    in
    Config.reset_rule_counts ();
    let state = List.fold_left execute_file state !file_queue in
    let state =
      if !Config.interactive_shell then toplevel Shell.execute_source state
      else state
    in
    Shell.finalize state;
    if !count_rules then print_rule_counts ()
  with Error.Error err ->
    Error.print err;
    exit 1
