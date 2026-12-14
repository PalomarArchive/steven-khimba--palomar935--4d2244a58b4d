# Erdős problem 935 in Lean

Let `M = n(n+1)...(n+ℓ)`, and let `Q₂(M)` be the product of those full prime
powers in `M` whose exponents are at least two. This project proves all three
parts of Erdős problem 935.

1. For fixed `ℓ ≥ 1` and every `ε > 0`, eventually `Q₂(M) < n^(2+ε)`.
2. For fixed `ℓ ≥ 2`, `Q₂(M)/n²` exceeds every fixed bound infinitely often.
3. For fixed `ℓ ≥ 2`, `Q₂(M)/n^(ℓ+1)` tends to zero.

[Challenge.lean](Challenge.lean) gives independent versions of the definition
and three target statements, with intentional proof holes. [Solution.lean](Solution.lean)
contains the proved versions. The Palomar workflow uses
[comparator.json](comparator.json) to compare all three theorems. Both modules fix the
same explicit definition of the powerful part. The final proofs permit only propositional extensionality, classical
choice and quotient soundness.

## Proof outline

Parts (i) and (iii) use the bundled, pinned OpenAI proof of the abc theorem.
Part (i) combines a fixed-shift radical estimate with a polynomial covering of
the points `0, -1, ..., -ℓ`. Removing the corresponding linear factors from
the auxiliary polynomial gives a lower bound for the radical of `M`. The
prime-by-prime inequality `Q₂(M) rad(M)² ≤ M²` then yields the claimed upper
bound after choosing the abc exponent sufficiently small.

Part (ii) adapts Daniel Veljjanoski's Pell-equation proof. Repeatedly cubing a
unit in `ℤ[√8]` produces solutions with controlled powers of three. These give
arbitrarily large powerful divisors of `n(n+1)(n+2)`, which also divide every
longer block in the statement.

Part (iii) applies abc to the consecutive factors and combines the resulting
radical estimate with the same prime-by-prime inequality. This proves that the
powerful part occupies a vanishing proportion of the full product.

## Scope and provenance

The three submitted theorem types were checked separately by definitional
equality against Formal Conjectures at commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The standalone solution does not
import those reference declarations. Max Guillabert previously formalised the
conditional implications from abc for parts (i) and (iii). This project makes
no priority claim for them. Part (ii) retains Daniel Veljjanoski's MIT-licensed
proof credit, and part (iii) retains the source credits from Left to Solve.

The project is a Palomar adaptation of the
[original standalone release](https://github.com/steven-khimba/open-math-agents/releases/tag/erdos935-v1.0.0).
Steven Kearney prepared and checked the integration with OpenAI Codex. See
[formalization.yaml](formalization.yaml) and [NOTICE](NOTICE) for detailed
sources, contributor credits, automation, licences and limitations. No
independent human review is claimed.

Run `lake build Challenge Solution` with the pinned Lean toolchain. The
Palomar mechanical workflow performs the authoritative rebuild, Comparator
check and axiom audit for the submitted snapshot.
