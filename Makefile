default: format
	dune build src/eff
.PHONY: default

format:
	dune build @fmt --auto-promote
.PHONY: format

release: format
	dune build --profile release
.PHONY: release

clean:
	dune clean
.PHONY: clean

test: default
	dune runtest
.PHONY: test

install: release
	dune install
.PHONY: install

uninstall: release
	dune uninstall
.PHONY: uninstall
