# Main statements in Lean

These excerpts reproduce declarations from the linked source files up to the start of the proofs. Local variables, namespaces and imports are supplied by their modules. The excerpts are for comparison with the paper. Run `python3 -IB statements.py` to compare them with the distributed Lean sources. For the actual proof check see [the build instructions](README.md) and [the replay log](replay/lean.log).

## The family and its maximum

In `Incidence.Arrays`, the parameter `k` counts the squares and corresponds to the paper’s `r`. The square definition includes a maximality field that enforces distinct complex rays. The tensor products give an orthonormal basis for each distinct pair. The conclusion of `family_bound` is uniform in the ambient space and family once the coefficient `l` is fixed. The maximum uses the standard complex coordinate space and includes zero.

[Coordinates.lean](formal/Incidence/Coordinates.lean)

```lean
abbrev Cell (n : ℕ) := Fin n × Fin n

structure Square (X : Cell n → E) : Prop where
  rows : ∀ i, ∃ e : OrthonormalBasis (Fin n) ℂ E, ∀ j, X (i,j) = e j
  cols : ∀ j, ∃ e : OrthonormalBasis (Fin n) ℂ E, ∀ i, X (i,j) = e i
  maximal : ∀ s t, X t ∈ ℂ ∙ X s → s = t

def Orthogonal (X Y : Cell n → E) :=
  ∃ e : OrthonormalBasis (Cell n) ℂ (E ⊗[ℂ] E), ∀ s, X s ⊗ₜ[ℂ] Y s = e s

structure Family (f : Fin k → Cell n → E) : Prop where
  order : 2 ≤ n
  many : 1 ≤ k
  square : ∀ i, Square (f i)
  pairs : ∀ i j, i ≠ j → Orthogonal (f i) (f j)

def parameter (n k : ℕ) : ℝ := ((n:ℝ)-1)/k
```

[Families.lean](formal/Incidence/Families.lean)

```lean
theorem parameter_diverges (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V] {k : ℕ} {f : Fin k → Cell n → V},
      Family f → B ≤ parameter n k

theorem family_bound (large : 1145/1241 < l) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V] {k : ℕ} {f : Fin k → Cell n → V},
      Family f → Real.log n < l*parameter n k*Real.log (parameter n k)
```

[Inversion.lean](formal/Incidence/Inversion.lean)

```lean
def attainable (n : ℕ) : Set ℕ :=
  {k | k = 0 ∨ ∃ f : Fin k → Cell n → EuclideanSpace ℂ (Fin n), Family f}

def maximumSize (n : ℕ) := sSup (attainable n)

theorem maximum_bound (large : 1145/1241 < l) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (maximumSize n : ℝ) ≤
      l*((n:ℝ)-1)/Real.log n *
        (Real.log (Real.log n) - Real.log (Real.log (Real.log n)) - Real.log l + ε)
```

## Finite sets and dimensions

In `Incidence`, `r` is the real-valued dimension, `d` is its natural-number version and `size` is the cardinality as a real number. The logarithm `logp` has base `p`.

[Closure.lean](formal/Incidence/Closure.lean)

```lean
abbrev Space (F : Type*) [AddCommGroup F] [Module ℂ F] := Submodule ℂ F

abbrev d (W : Space E) : ℕ := finrank ℂ W

abbrev r (W : Space E) : ℝ := d W
```

[Count.lean](formal/Incidence/Count.lean)

```lean
abbrev size (A : Finset Z) : ℝ := A.card
```

[Rays.lean](formal/Incidence/Rays.lean)

```lean
def inside (A : Finset E) (R : Space E) := A.filter fun x => x ∈ R
```

[Tensor.lean](formal/Incidence/Tensor.lean)

```lean
def sp (S : Finset E) : Space E := Submodule.span ℂ (S : Set E)
```

[Units.lean](formal/Incidence/Units.lean)

```lean
def logp (p x : ℝ) := Real.log x / Real.log p
```

## Hypotheses for the geometric bound

Take one nonzero vector per ray. The zero subspace automatically satisfies `Mass`. Each subset with more than one representative spans at least two dimensions. A linear functional on that span extends to the ambient space, so `Hyperplanes` expresses the cut in the paper. The sparsity parameter in `SparseSpan` is twice the coefficient of the codimension threshold.

[Mass.lean](formal/Incidence/Mass.lean)

```lean
def Mass (p : ℝ) (X : Finset E) :=
  ∀ R : Space E, size (inside X R) ≤ r R * p^(d R - 1)
```

[Incidences.lean](formal/Incidence/Incidences.lean)

```lean
def Hyperplanes (p : ℝ) (X : Finset E) :=
  ∀ C ⊆ X, 1 < C.card → ∃ f : E →ₗ[ℂ] ℂ, (∃ x ∈ C, f x ≠ 0) ∧
    size C ≤ 2*p*size (C.filter fun x => f x = 0)
```

[Restriction.lean](formal/Incidence/Restriction.lean)

```lean
def SparseSpan (p η : ℝ) (X : Finset E) :=
  ∀ S : Space E, S ≤ sp X → r S + (η/2)*p ≤ r (sp X) →
    size (inside X S) ≤ 1/p^3*size X
```

## Orthogonality and its asymptotic estimate

The left set `X` corresponds to `A`. Only this set needs cuts and sparsity. The uniform statement uses a lower bound only on the size of the right set. In `geometric_limit`, `L` is a filter, for instance the limit along a sequence. Both spaces and sets may vary. Finite sets in a larger space can be restricted to their joint span.

[Hermitian.lean](formal/Incidence/Hermitian.lean)

```lean
def perpendicular (X B : Finset E) :=
  ∑ y ∈ B, size (X.filter fun x => ⟪x,y⟫_ℂ = 0)

theorem orthogonal_incidence (hd : 0 < δ) (hg : 8*δ < γ) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ p in atTop,
    ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (X B : Finset V), X.Nonempty → B.Nonempty → Mass p X → Mass p B →
    Hyperplanes p X → SparseSpan p η X →
    (γ-η)*p ≤ logp p (size X) → logp p (size X) ≤ (γ+η)*p →
    (γ-η)*p ≤ logp p (size B) → r (sp X) + r (sp B ⊓ (sp X)ᗮ) ≤ (γ+δ)*p →
    perpendicular X B < c/p * size X * size B
```

[Asymptotic.lean](formal/Incidence/Asymptotic.lean)

```lean
theorem geometric_limit (hd : 0 < δ) (hg : 8*δ < γ)
    {V : ι → Type u} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (X B : ∀ i, Finset (V i)) (hp : Tendsto p L atTop)
    (left : Tendsto (fun i => logp (p i) (size (X i)) / p i) L (𝓝 γ))
    (right : Tendsto (fun i => logp (p i) (size (B i)) / p i) L (𝓝 γ))
    (thin : ∀ η : ℝ, 0 < η → ∀ᶠ i in L, SparseSpan (p i) η (X i))
    (ok : ∀ᶠ i in L, (X i).Nonempty ∧ (B i).Nonempty ∧ Mass (p i) (X i) ∧
      Mass (p i) (B i) ∧ Hyperplanes (p i) (X i) ∧
      r (sp (X i)) + r (sp (B i) ⊓ (sp (X i))ᗮ) ≤ (γ+δ)*p i) :
    Tendsto (fun i => p i * perpendicular (X i) (B i) / (size (X i) * size (B i))) L (𝓝 0)
```

## The midpoint estimate in Section 3

Here `overlap` is the trace of the product of two orthogonal projectors. For this application the proof in `Incidence.Groups` evaluates traces on the available tight frame. In `Tight.joint` the term `r Q - r (Q ⊓ Pᗮ)` is the rank of the pairing. See also [the second cost](formal/Incidence/Outside.lean) and [the aggregate estimate](formal/Incidence/Aggregate.lean).

[Frame.lean](formal/Incidence/Frame.lean)

```lean
def proj (x : E) := (innerₛₗ ℂ x).smulRight x
```

[Tight.lean](formal/Incidence/Tight.lean)

```lean
structure Tight (S : Finset E) (n : ℝ) : Prop where
  unit : ∀ s ∈ S, ‖s‖ = 1
  total : ∀ x : E, (∑ s ∈ S, proj s x) = (n:ℂ) • x
```

[Overlap.lean](formal/Incidence/Overlap.lean)

```lean
def axis (W : Space E) (i : Fin (d W)) : E := stdOrthonormalBasis ℂ W i

def weight (W : Space E) (x : E) := ‖W.starProjection x‖^2

def overlap (W R : Space E) := ∑ i, weight W (axis R i)
```

[Midpoint.lean](formal/Incidence/Midpoint.lean)

```lean
theorem Tight.joint (t : Tight S n) (hn : 0 < n) (U P Q : Space E) :
    2 * (overlap U P + overlap U Q - r U) ≤ r Q - r (Q ⊓ Pᗮ) + overlap P Q
```
