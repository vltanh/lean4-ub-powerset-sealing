PDFLATEX ?= pdflatex
TEXFLAGS ?= -interaction=nonstopmode -halt-on-error -file-line-error

.PHONY: all paper lean clean

all: paper

lean:
	lake build
	lake env lean Audit.lean

paper:
	cd paper && $(PDFLATEX) $(TEXFLAGS) FullSealing.tex
	cd paper && $(PDFLATEX) $(TEXFLAGS) FullSealing.tex
	cd paper && $(PDFLATEX) $(TEXFLAGS) FullSealing.tex

clean:
	rm -f paper/FullSealing.aux paper/FullSealing.log paper/FullSealing.out paper/FullSealing.toc
