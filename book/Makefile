# Build the thesis: latex -> bibtex -> latex x3 -> dvips -> ps2pdf.
# Three passes after bibtex, not two: from a clean tree the table of contents grows between the
# first passes, and with only two the hyperref link targets in the contents land two pages off
# (the third pass still says "Label(s) may have changed"; the fourth is silent and stable).
# Intermediate files go to $(BUILD)/ so the sources (and the 2008 main.pdf) stay untouched.

BUILD   := build
LATEX   := latex -interaction=nonstopmode -halt-on-error -output-directory=$(BUILD)
SOURCES := $(wildcard *.tex) macros.sty breakurl.sty main.bib

.PHONY: all clean

all: $(BUILD)/main.pdf

$(BUILD)/main.dvi: $(SOURCES)
	mkdir -p $(BUILD)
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
