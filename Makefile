PDFLATEX ?= pdflatex
TEXFLAGS ?= -interaction=nonstopmode -halt-on-error -file-line-error

.PHONY: all paper clean

all: paper

paper:
	cd paper && $(PDFLATEX) $(TEXFLAGS) FullSealing.tex
	cd paper && $(PDFLATEX) $(TEXFLAGS) FullSealing.tex
	cd paper && $(PDFLATEX) $(TEXFLAGS) FullSealing.tex

clean:
	rm -f paper/FullSealing.aux paper/FullSealing.log paper/FullSealing.out paper/FullSealing.toc
