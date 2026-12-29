.PHONY: all paper proofs verify
all: paper proofs verify

paper:
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex
	cd paper && bibtex main
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex
	! grep -E 'undefined references|undefined citations|Overfull|LaTeX Warning' paper/main.log

proofs:
	cd lean && lake build
	cd lean && lake env lean audit.lean > audit.log
	python3 -B verify/check_audit.py

verify:
	python3 -B verify/verify_barriers.py
