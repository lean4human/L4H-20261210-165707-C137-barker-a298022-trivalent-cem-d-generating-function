import Mathlib

inductive CemDVertex
  | S (m k : ℤ)
  | U (m k : ℤ)
  | D (m k : ℤ)

private def cemDAdjacent : CemDVertex → CemDVertex → Prop
  | .S m k, .S p q => m = p ∧ (k = q + 1 ∨ q = k + 1)
  | .S m k, .U p q => m = p ∧ k = q
  | .U m k, .S p q => m = p ∧ k = q
  | .S m k, .D p q => m = p + 1 ∧ k = q
  | .D m k, .S p q => p = m + 1 ∧ k = q
  | .U m k, .D p q => m = p ∧ (q = k - 1 ∨ q = k)
  | .D m k, .U p q => m = p ∧ (k = q - 1 ∨ k = q)
  | _, _ => False

def cemDGraph : SimpleGraph CemDVertex where
  Adj := cemDAdjacent
  symm := ⟨by intro u v h; cases u <;> cases v <;> simp only [cemDAdjacent] at * <;> omega⟩
  loopless := ⟨by intro u h; cases u <;> simp only [cemDAdjacent] at h <;> omega⟩

def cemDRoot : CemDVertex := .U 0 0

noncomputable def cemDShell (n : ℕ) : ℕ :=
  Set.ncard {v | cemDGraph.dist cemDRoot v = n}

def wishpool_target_prop : Prop :=
  (1 - PowerSeries.X)^2 * (1 + PowerSeries.X + PowerSeries.X^2) *
    (PowerSeries.mk fun n => (cemDShell n : ℤ)) =
  1 + 2*PowerSeries.X + 4*PowerSeries.X^2 + 4*PowerSeries.X^3 +
    3*PowerSeries.X^4 + 2*PowerSeries.X^5 - 2*PowerSeries.X^8
