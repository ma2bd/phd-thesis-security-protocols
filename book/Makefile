# Build the thesis: latex -> bibtex -> latex x3 -> dvips -> ps2pdf.
# Three passes after bibtex, not two: from a clean tree the table of contents grows between the
# first passes, and with only two the hyperref link targets in the contents land two pages off
# (the third pass still says "Label(s) may have changed"; the fourth is silent and stable).
# Intermediate files go to $(BUILD)/ so the sources (and the 2008 main.pdf) stay untouched.

BUILD   := build
LATEX   := latex -interaction=nonstopmode -halt-on-error -output-directory=$(BUILD)
SOURCES := $(wildcard *.tex) macros.sty breakurl.sty main.bib

# The colophon on the verso of the cover names the branch and commit the PDF was built from.
# `titre.tex' reads them from $(BUILD)/version.tex, rewritten on every run but only replaced when
# it changes, so an unchanged tree does not trigger the four passes. CI sets GIT_BRANCH itself,
# since a pull-request checkout is detached.
GIT_BRANCH ?= $(shell git rev-parse --abbrev-ref HEAD 2>/dev/null || echo unknown)
GIT_COMMIT ?= $(shell git describe --always --dirty 2>/dev/null || echo unknown)
GIT_DATE   ?= $(shell git log -1 --format=%cs 2>/dev/null || echo unknown)

.PHONY: all clean FORCE

all: $(BUILD)/main.pdf

$(BUILD)/version.tex: FORCE
	mkdir -p $(BUILD)
	printf '\\def\\editionbranch{%s}\n\\def\\editioncommit{%s}\n\\def\\editiondate{%s}\n' \
	  '$(GIT_BRANCH)' '$(GIT_COMMIT)' '$(GIT_DATE)' > $@.tmp
	if cmp -s $@.tmp $@; then rm -f $@.tmp; else mv $@.tmp $@; fi

FORCE:

$(BUILD)/main.dvi: $(SOURCES) $(BUILD)/version.tex
	$(LATEX) main.tex
	cd $(BUILD) && BIBINPUTS=..: bibtex main
	$(LATEX) main.tex
	$(LATEX) main.tex
	$(LATEX) main.tex

$(BUILD)/main.ps: $(BUILD)/main.dvi
	dvips -Ppdf -t a4 $< -o $@

$(BUILD)/main.pdf: $(BUILD)/main.ps
	ps2pdf -dALLOWPSTRANSPARENCY -sPAPERSIZE=a4 $< $@

clean:
	rm -rf $(BUILD)
