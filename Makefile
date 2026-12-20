PYTHON ?= python3
.PHONY: all pdf single check verify compare
all: pdf
pdf single check verify compare:
	$(PYTHON) review/build.py $@
