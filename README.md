# Orthogonal incidences of complex rays and families of maximal quantum Latin squares

**Version 1.0, 21 December 2026.** Author: Sergio Hernandez Lopez (Accon Smart, Spain), ORCID [0009-0005-5391-1259](https://orcid.org/0009-0005-5391-1259). Start with [the paper](upper.pdf). The [TeX source](upper.tex) contains all references. The argument is self-contained.

## Result

Let r ≥ 1 count pairwise orthogonal squares of order n, each with n² distinct rays, and put p = (n−1)/r. Theorem 1.1 gives

    limsup log(n)/(p log(p)) ≤ 1145/1241.

In particular any fixed coefficient greater than 1145/1241 works in front of n log log n / log n for sufficiently large n. The result includes the displayed inversion in Theorem 1.1 with an arbitrary fixed positive epsilon. The finite threshold is unspecified. Theorem 4.1 is a separate incidence estimate for complex rays under three geometric hypotheses. Section 8 gives an equivalent uniform estimate and records the parameters used in the formal proof. No optimality claim is made for the coefficient.

The [selected definitions and theorem statements](STATEMENTS.md) are extracted from the Lean files by [statements.py](statements.py). The extraction can be checked without building Lean.

## How to check the proof

1. Inspect the marking and grouping in Sections 2–3. The lower bound on group size and the uniform small mass in subspaces are both used later. The same center is used for both conditional marginals in the variance estimate.
2. Check Lemma 4.3 against [Rank.lean](formal/Incidence/Rank.lean). A contraction works when the cut retains the current intersection with the projection kernel. A drop in that intersection pays for a different induction step.
3. In Sections 4–5 check [weighted lines](formal/Incidence/Lines.lean), [the local cap](formal/Incidence/Mark.lean) and [the light direction bound](formal/Incidence/Light.lean). Two marks suffice on each line. Distinguish the distribution of a pivot from the conditional law of the point being projected.
4. Compare Sections 6–7 with [Ramp.lean](formal/Incidence/Ramp.lean), [Closure.lean](formal/Incidence/Closure.lean), [Laws.lean](formal/Incidence/Laws.lean) and [Engine.lean](formal/Incidence/Engine.lean). At a given step the acceptable incidences form the sets used for counting directions. In the late steps both acceptability and escape from the list are needed. The ambient space consists of the span of A. The kernels in the code are the hyperplanes perpendicular to elements of B, allowing the entire space for a zero projection.
5. In Section 8 compare the scalar [finite criterion](formal/Incidence/Criterion.lean), [calibration](formal/Incidence/Calibration.lean) and [uniform incidence estimate](formal/Incidence/Incidences.lean). Lean checks the passage from a bilinear pairing to [orthogonality of complex rays](formal/Incidence/Hermitian.lean), including conjugation, and the [limit of the scaled incidence density](formal/Incidence/Asymptotic.lean) in varying finite-dimensional spaces. The geometric result uses a single inverse-cubic sparsity bound at the specified codimensions.
6. Compare the definition of a family in [Coordinates.lean](formal/Incidence/Coordinates.lean) to Section 1. Row, column and pairwise tensor product bases are explicit, as is the requirement of distinct rays in each square. [Dimension.lean](formal/Incidence/Dimension.lean) proves the rank budget by an injective map. See [Compression.lean](formal/Incidence/Compression.lean) and [FlatMass.lean](formal/Incidence/FlatMass.lean) for the subspace argument.
7. For the passage from one selected square to the geometric theorem, start with [Reserves.lean](formal/Incidence/Reserves.lean) and [SampleRow.lean](formal/Incidence/SampleRow.lean) for the marked estimate. The variance and cost estimates count a group once per covered cell. [Midpoint.lean](formal/Incidence/Midpoint.lean) bounds the joint overlap of two projections with a third. [Outside.lean](formal/Incidence/Outside.lean) uses it to charge for mass outside the other group’s neighbourhood. The scalar constants are in [Coefficients.lean](formal/Incidence/Coefficients.lean). See [Aggregate.lean](formal/Incidence/Aggregate.lean), [Transport.lean](formal/Incidence/Transport.lean) and [Contradiction.lean](formal/Incidence/Contradiction.lean). The finite estimate in [Unbounded.lean](formal/Incidence/Unbounded.lean) gives divergence of p independently of the incidence argument.
8. The end-to-end proof of Theorem 1.1 starts with the family hypotheses. In [Families.lean](formal/Incidence/Families.lean), `Incidence.Arrays.parameter_diverges` and `Incidence.Arrays.family_bound` give the equivalent uniform formulation for all sufficiently large n, quantifying over the families after choosing the threshold. In [Inversion.lean](formal/Incidence/Inversion.lean), `Incidence.Arrays.maximum_bound` applies this to the largest attainable size in complex n-space, taking zero if no nonempty family exists.

## Reproduction

Run from the extracted directory.

    sha256sum -c SHA256SUMS
    python3 -IB verify.py

The second command runs standard-library Python tests with exact integer and rational arithmetic. First [finite_square.py](finite_square.py) constructs an order-nine square from third roots of unity. It checks the matrix identities, 4,599 subspaces generated by row entries and three groupings with unequal sizes, repeated spans and uncovered cells. It checks both sampling marginals, the variance inequality, the two costs, the rank of the pairing and the inequality for mass outside a neighbourhood. Counting each group once fails to give the correct mass. Some low-cost pairs have probability zero and are nonorthogonal. The small groups test the finite algebra only. None of the 259 crossed estimates here needs the saving term.

[outside.py](outside.py) exercises that term on a square of order 28. Seven blocks of dimension four are arranged according to addition modulo seven. The entries inside a block are unit quaternions treated as real vectors. The program checks all 306,936 pairs for distinct rays and all 21,168 row and column pairs for orthogonality using integer arithmetic. Two selected spans of dimension 24 have pairing rank 20. Both orientations admit 20 sampled pairs and need the outside charge in the crossed estimate. This tests the finite argument below the asymptotic threshold.

[projections.py](projections.py) tests the projection inequality independently. It uses exact real matrices for complex lines and their complements in two and three dimensions, as well as the zero and identity projections. The 595,448 ordered triples include 17,016 violations of the stronger claim obtained by replacing the rank of the pairing by the trace. In the scalar estimates 178 tests fail if the coefficient 25/48 is raised to 3/5. A separate set of scalar tests shows why the outside term enters the proof. These scalar tests do not assert realizability by a family of squares.

The remaining code checks projective entropy inequalities on 12 configurations, the conditional loss with two flags, projective lines via exterior coordinates, the rank of the squares over the rationals, 497,820 individual steps across 1,650 quadratic allowances and 1,650 further rounded schedules near the endpoint. For supports of at most 13 nonzero points in the line tests it enumerates all nonempty subsets to get the optimal spread parameter. It compares all public theorem names with the list inspected for axioms. Negative controls show what goes wrong when omitting the exceptional set in submodularity or using one mark in the local off-diagonal estimate. The reported failures without that term are expected counterexamples to the stronger assertion. Compare with [recorded output](replay/checks.log). These tests can disprove a proposed finite identity on the samples. They cannot establish an asymptotic claim.

With Lean 4.37.0 and the dependency revisions pinned in the manifest, run

    cd formal
    lake exe cache get
    python3 -IB check.py

Lake needs access to the pinned dependencies or a matching local checkout and build cache. The test used a pinned Mathlib dependency cache. The archive excludes third-party dependencies and generated build artifacts. The command checks the project, revision identifiers and [the inventory](formal/inventory.py), audits 524 public theorems for reliance on axioms and replays all 90 local modules in Lean’s kernel. See [the recorded log](replay/lean.log). The audited dependencies are confined to propositional extensionality, classical choice and quotient soundness.

To rebuild the paper from the archive root run pdfLaTeX three times.

    pdflatex -no-shell-escape -halt-on-error upper.tex
    pdflatex -no-shell-escape -halt-on-error upper.tex
    pdflatex -no-shell-escape -halt-on-error upper.tex

A local test reproduced the PDF using the same TeX installation. Changes in TeX engines, package versions or fonts can change the bytes.

## AI assistance

The work used AI assistance, as described in the manuscript. The author takes full responsibility for its content.

## Licence

Code: [MIT](LICENSE). Manuscript: [CC BY 4.0](LICENSE-PAPER). Third-party data keep their own terms; see [THIRD-PARTY-NOTICES.md](THIRD-PARTY-NOTICES.md). [How to cite](CITATION.cff).
