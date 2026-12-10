import Mathlib

open scoped BigOperators

noncomputable def BeneditoSierra.partialTraceLeft {α β : Type} [Fintype α]
    (ρ : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  fun i j => ∑ k : α, ρ (k, i) (k, j)

noncomputable def BeneditoSierra.partialTraceRight {α β : Type} [Fintype β]
    (ρ : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun i j => ∑ k : β, ρ (i, k) (j, k)

noncomputable def BeneditoSierra.bloch (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * (ρ 0 1).re, -2 * (ρ 0 1).im, (ρ 0 0).re - (ρ 1 1).re]

structure BeneditoSierra.CanonicalState where
  lambda0 : ℝ
  lambda1 : ℝ
  lambda2 : ℝ
  lambda3 : ℝ
  lambda4 : ℝ
  phi : ℝ

def BeneditoSierra.isCanonical (ψ : BeneditoSierra.CanonicalState) : Prop :=
  0 ≤ ψ.lambda0 ∧ ψ.lambda0 ≤ 1 ∧
  0 ≤ ψ.lambda1 ∧ ψ.lambda1 ≤ 1 ∧
  0 ≤ ψ.lambda2 ∧ ψ.lambda2 ≤ 1 ∧
  0 ≤ ψ.lambda3 ∧ ψ.lambda3 ≤ 1 ∧
  0 ≤ ψ.lambda4 ∧ ψ.lambda4 ≤ 1 ∧
  ψ.lambda0 ^ 2 + ψ.lambda1 ^ 2 + ψ.lambda2 ^ 2 + ψ.lambda3 ^ 2 + ψ.lambda4 ^ 2 = 1 ∧
  0 ≤ ψ.phi ∧ ψ.phi ≤ Real.pi

noncomputable def BeneditoSierra.amplitudes (ψ : BeneditoSierra.CanonicalState) (i j k : Fin 2) : ℂ :=
  if i = 0 then (if j = 0 ∧ k = 0 then (ψ.lambda0 : ℂ) else 0)
  else if j = 0 then
    (if k = 0 then (ψ.lambda1 : ℂ) * Complex.exp ((ψ.phi : ℂ) * Complex.I)
    else (ψ.lambda2 : ℂ))
  else if k = 0 then (ψ.lambda3 : ℂ) else (ψ.lambda4 : ℂ)

noncomputable def BeneditoSierra.jointDensity (ψ : BeneditoSierra.CanonicalState) :
    Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ :=
  fun p q => BeneditoSierra.amplitudes ψ p.1 p.2.1 p.2.2 *
    star (BeneditoSierra.amplitudes ψ q.1 q.2.1 q.2.2)

noncomputable def BeneditoSierra.rhoA (ψ : BeneditoSierra.CanonicalState) : Matrix (Fin 2) (Fin 2) ℂ :=
  BeneditoSierra.partialTraceRight (BeneditoSierra.jointDensity ψ)

noncomputable def BeneditoSierra.rhoB (ψ : BeneditoSierra.CanonicalState) : Matrix (Fin 2) (Fin 2) ℂ :=
  BeneditoSierra.partialTraceRight (BeneditoSierra.partialTraceLeft (BeneditoSierra.jointDensity ψ))

noncomputable def BeneditoSierra.rhoC (ψ : BeneditoSierra.CanonicalState) : Matrix (Fin 2) (Fin 2) ℂ :=
  BeneditoSierra.partialTraceLeft (BeneditoSierra.partialTraceLeft (BeneditoSierra.jointDensity ψ))

noncomputable def BeneditoSierra.blochVectors (ψ : BeneditoSierra.CanonicalState) :
    Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![BeneditoSierra.bloch (BeneditoSierra.rhoA ψ), BeneditoSierra.bloch (BeneditoSierra.rhoB ψ), BeneditoSierra.bloch (BeneditoSierra.rhoC ψ)]

noncomputable def BeneditoSierra.blochLengths (ψ : BeneditoSierra.CanonicalState) : ℝ × ℝ × ℝ :=
  (Real.sqrt (∑ i : Fin 3, (BeneditoSierra.blochVectors ψ 0 i) ^ 2),
    Real.sqrt (∑ i : Fin 3, (BeneditoSierra.blochVectors ψ 1 i) ^ 2),
    Real.sqrt (∑ i : Fin 3, (BeneditoSierra.blochVectors ψ 2 i) ^ 2))

def BeneditoSierra.cayley (t : Fin 2 → Fin 2 → Fin 2 → ℂ) : ℂ :=
  t 0 0 0 ^ 2 * t 1 1 1 ^ 2 + t 0 0 1 ^ 2 * t 1 1 0 ^ 2 +
    t 0 1 0 ^ 2 * t 1 0 1 ^ 2 + t 1 0 0 ^ 2 * t 0 1 1 ^ 2 -
    2 * (t 0 0 0 * t 0 0 1 * t 1 1 0 * t 1 1 1 +
      t 0 0 0 * t 0 1 0 * t 1 0 1 * t 1 1 1 +
      t 0 0 0 * t 1 0 0 * t 0 1 1 * t 1 1 1 +
      t 0 0 1 * t 0 1 0 * t 1 0 1 * t 1 1 0 +
      t 0 0 1 * t 1 0 0 * t 0 1 1 * t 1 1 0 +
      t 0 1 0 * t 1 0 0 * t 0 1 1 * t 1 0 1) +
    4 * (t 0 0 0 * t 0 1 1 * t 1 0 1 * t 1 1 0 +
      t 0 0 1 * t 0 1 0 * t 1 0 0 * t 1 1 1)

noncomputable def BeneditoSierra.tangle (ψ : BeneditoSierra.CanonicalState) : ℝ := 4 * ‖BeneditoSierra.cayley (BeneditoSierra.amplitudes ψ)‖

noncomputable def BeneditoSierra.jInvariants (ψ : BeneditoSierra.CanonicalState) : Fin 5 → ℝ :=
  let j1 := Complex.normSq ((ψ.lambda1 * ψ.lambda4 : ℝ) *
    Complex.exp ((ψ.phi : ℂ) * Complex.I) - (ψ.lambda2 * ψ.lambda3 : ℝ))
  ![j1, ψ.lambda0 ^ 2 * ψ.lambda2 ^ 2, ψ.lambda0 ^ 2 * ψ.lambda3 ^ 2,
    ψ.lambda0 ^ 2 * ψ.lambda4 ^ 2,
    ψ.lambda0 ^ 2 * (j1 + ψ.lambda2 ^ 2 * ψ.lambda3 ^ 2 -
      ψ.lambda1 ^ 2 * ψ.lambda4 ^ 2)]

def BeneditoSierra.isGHZ (ψ : BeneditoSierra.CanonicalState) : Prop := ψ.lambda0 * ψ.lambda4 ≠ 0

def BeneditoSierra.isType5 (ψ : BeneditoSierra.CanonicalState) : Prop :=
  ψ.lambda0 ≠ 0 ∧ ψ.lambda1 ≠ 0 ∧ ψ.lambda2 ≠ 0 ∧ ψ.lambda3 ≠ 0 ∧
    ψ.lambda4 ≠ 0 ∧ ∀ k : Fin 5, BeneditoSierra.jInvariants ψ k ≠ 0

def BeneditoSierra.normSquared (r : ℝ × ℝ × ℝ) : ℝ := r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2

def BeneditoSierra.V_line : Set (EuclideanSpace ℝ (Fin 3)) :=
  Set.range (fun t : ℝ => WithLp.toLp 2 ![t, t, t])

def BeneditoSierra.euclideanVector (r : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r.1, r.2.1, r.2.2]

noncomputable def BeneditoSierra.distanceToDiagonal (r : ℝ × ℝ × ℝ) : ℝ :=
  Metric.infDist (BeneditoSierra.euclideanVector r) BeneditoSierra.V_line

def wishpool_target_prop : Prop :=
  ∃ F : (ℝ × ℝ × ℝ) → ℝ,
    (∀ r, 0 ≤ F r) ∧
      ∀ ψ, BeneditoSierra.isCanonical ψ → BeneditoSierra.isGHZ ψ → ¬ BeneditoSierra.isType5 ψ →
        BeneditoSierra.tangle ψ = 1 - BeneditoSierra.normSquared (BeneditoSierra.blochLengths ψ) / 3 -
          BeneditoSierra.distanceToDiagonal (BeneditoSierra.blochLengths ψ) * F (BeneditoSierra.blochLengths ψ)
