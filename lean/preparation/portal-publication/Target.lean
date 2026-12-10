import Mathlib

/-- A finite abstract simplicial complex with precisely the vertices `Fin n`. -/
def LeeLimNevoFourTorusIsComplex {n : ℕ} (K : Finset (Finset (Fin n))) : Prop :=
  ∅ ∈ K ∧
  (∀ v : Fin n, {v} ∈ K) ∧
  (∀ s ∈ K, ∀ t : Finset (Fin n), t ⊆ s → t ∈ K)

/-- Ordered simplices of a given dimension. Cochains are evaluated only here. -/
def LeeLimNevoFourTorusIsSimplex {n : ℕ} (K : Finset (Finset (Fin n))) (k : ℕ)
    (vertices : List (Fin n)) : Prop :=
  vertices.length = k + 1 ∧
  vertices.Pairwise (fun v w => v < w) ∧
  vertices.toFinset ∈ K

abbrev LeeLimNevoFourTorusCochain (n : ℕ) := List (Fin n) → ℤ

/-- The alternating simplicial coboundary on increasing vertex lists. -/
def leeLimNevoFourTorusCoboundary {n : ℕ} (f : LeeLimNevoFourTorusCochain n)
    (vertices : List (Fin n)) : ℤ :=
  (Finset.range vertices.length).sum (fun i =>
    (-1 : ℤ) ^ i * f (vertices.eraseIdx i))

def LeeLimNevoFourTorusIsCocycle {n : ℕ} (K : Finset (Finset (Fin n))) (k : ℕ)
    (f : LeeLimNevoFourTorusCochain n) : Prop :=
  ∀ vertices, LeeLimNevoFourTorusIsSimplex K (k + 1) vertices → leeLimNevoFourTorusCoboundary f vertices = 0

/-- Equality modulo integral coboundaries in ordinary (unreduced) cohomology. -/
def LeeLimNevoFourTorusCohomologous {n : ℕ} (K : Finset (Finset (Fin n))) (k : ℕ)
    (f g : LeeLimNevoFourTorusCochain n) : Prop :=
  match k with
  | 0 => ∀ vertices, LeeLimNevoFourTorusIsSimplex K 0 vertices → f vertices = g vertices
  | j + 1 => ∃ b : LeeLimNevoFourTorusCochain n, ∀ vertices, LeeLimNevoFourTorusIsSimplex K (j + 1) vertices →
      f vertices - g vertices = leeLimNevoFourTorusCoboundary b vertices

/-- Iterated Alexander–Whitney cup product of degree-one cochains.
    The empty product represents the degree-zero unit. -/
def leeLimNevoFourTorusCupMonomial {n : ℕ} (g : Fin 4 → LeeLimNevoFourTorusCochain n) :
    List (Fin 4) → List (Fin n) → ℤ
  | [], _ => 1
  | i :: is, v :: w :: vs => g i [v, w] * leeLimNevoFourTorusCupMonomial g is (w :: vs)
  | _ :: _, _ => 0

/-- The degree-k basis index of the exterior algebra on four generators. -/
abbrev LeeLimNevoFourTorusExteriorIndex (k : ℕ) := {s : Finset (Fin 4) // s.card = k}

def leeLimNevoFourTorusMonomial {n k : ℕ} (g : Fin 4 → LeeLimNevoFourTorusCochain n)
    (s : LeeLimNevoFourTorusExteriorIndex k) : LeeLimNevoFourTorusCochain n :=
  leeLimNevoFourTorusCupMonomial g (([0, 1, 2, 3] : List (Fin 4)).filter
    (fun i => decide (i ∈ s.val)))

noncomputable def leeLimNevoFourTorusLinearCombination {n : ℕ} (g : Fin 4 → LeeLimNevoFourTorusCochain n)
    (k : ℕ) (a : LeeLimNevoFourTorusExteriorIndex k → ℤ) : LeeLimNevoFourTorusCochain n :=
  fun vertices => Finset.univ.sum (fun s : LeeLimNevoFourTorusExteriorIndex k =>
    a s * leeLimNevoFourTorusMonomial g s vertices)

/-- The integral cohomology ring is exterior on four degree-one generators.
    In every degree the ordered cup monomials must be cocycles and their
    classes must be a Z-basis, expressed by unique coefficients modulo
    coboundaries. This includes H^0 and the vanishing in all degrees > 4. -/
def LeeLimNevoFourTorusHasFourTorusRing {n : ℕ} (K : Finset (Finset (Fin n))) : Prop :=
  ∃ g : Fin 4 → LeeLimNevoFourTorusCochain n,
    (∀ i, LeeLimNevoFourTorusIsCocycle K 1 (g i)) ∧
    (∀ (k : ℕ) (s : LeeLimNevoFourTorusExteriorIndex k),
      LeeLimNevoFourTorusIsCocycle K k (leeLimNevoFourTorusMonomial g s)) ∧
    (∀ (k : ℕ) (f : LeeLimNevoFourTorusCochain n),
      LeeLimNevoFourTorusIsCocycle K k f →
      ∃! a : LeeLimNevoFourTorusExteriorIndex k → ℤ,
        LeeLimNevoFourTorusCohomologous K k f (leeLimNevoFourTorusLinearCombination g k a))

/-- Lee–Lim–Nevo, Conjecture 4.1, d = 4, with integral coefficients. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (K : Finset (Finset (Fin n))),
    LeeLimNevoFourTorusIsComplex K →
    LeeLimNevoFourTorusHasFourTorusRing K →
    31 ≤ n
