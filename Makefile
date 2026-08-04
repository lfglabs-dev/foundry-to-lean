.PHONY: build test test-secure-io test-cli test-forge example-balancer-reclamm trust boundaries format mermaid check clean

build:
	lake build

test: build

test-secure-io:
	lake build secure-io-test
	.lake/build/bin/secure-io-test

test-cli: build
	python3 scripts/test_cli.py

test-forge:
	FOUNDRY_PROFILE=default forge test --root FoundryToLean/Compiler/fixtures --use "$$(command -v solc)"

example-balancer-reclamm:
	bash examples/balancer-reclamm/check.sh

trust: build
	python3 scripts/check_trust.py
	python3 scripts/check_axioms.py

boundaries:
	python3 scripts/check_boundaries.py

format:
	@if git rev-parse --verify HEAD >/dev/null 2>&1; then \
		git diff --check "$$(git hash-object -t tree /dev/null)" HEAD; \
	fi
	git diff --cached --check
	git diff --check

mermaid:
	bash scripts/check_mermaid.sh

check: build test-secure-io test-cli test-forge example-balancer-reclamm trust boundaries format mermaid
	@echo "All foundry-to-lean checks passed."

clean:
	lake clean
	forge clean --root FoundryToLean/Compiler/fixtures
	forge clean --root examples/balancer-reclamm
