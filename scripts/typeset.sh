#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/../manuscript"
case "$#" in
  0) dest=../tmp/pdfs ;;
  1) if [ "$1" != --preview ]; then echo "Usage: $0 [--preview]" >&2; exit 2; fi
     dest=../tmp/preview ;;
  *) echo "Usage: $0 [--preview]" >&2; exit 2 ;;
esac
mkdir -p "$dest"
for i in 1 2 3 4; do
  pdflatex -interaction=nonstopmode -file-line-error -halt-on-error -output-directory="$dest" main.tex > "$dest/pass$i.txt" || { tail -38 "$dest/pass$i.txt"; exit 1; }
  tail -4 "$dest/pass$i.txt"
  if ! grep -Eq 'Rerun to get|undefined references|rerunfilecheck Warning|There were undefined|Label\(s\) may have changed' "$dest/main.log"; then
    if [ "$#" -eq 0 ]; then
      mkdir -p ../output/pdf
      cp "$dest/main.pdf" ../output/pdf/curvature-working.pdf
    else
      echo 'Preview written to tmp/preview/main.pdf'
    fi
    exit 0
  fi
done
echo "The references have not stabilized. Check $dest/main.log."
exit 1
