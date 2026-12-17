.PHONY: check pdf verify

# Fast checks for the indexed edition. An edited draft may need fresh indexes.
check:
	python3 scripts/check_foundations.py
	sha256sum --check output/SHA256SUMS

# Preview direct edits without replacing the archived PDF or its indexes.
pdf:
	bash scripts/typeset.sh --preview

# Compare the checked edition with the ZIP and compile all four volumes in isolation.
verify:
	python3 scripts/verify_archive.py
