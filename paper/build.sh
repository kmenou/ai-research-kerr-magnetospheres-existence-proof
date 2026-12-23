#!/bin/sh
# Compiles paper.tex.  Three runs are needed for the numbers and the table of contents.
set -e
cd "$(dirname "$0")"
mkdir -p build
for i in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory build paper.tex > build/paper.screen || { tail -30 build/paper.screen; exit 1; }
done
if grep -q 'undefined' build/paper.log; then grep 'undefined' build/paper.log; exit 1; fi
mv build/paper.pdf .
rm -r build
ls -l paper.pdf
