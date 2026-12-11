import Mathlib

def wishpool_target_prop : Prop :=
  let besselK : ℝ → ℝ → ℝ := fun ν u =>
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-u * Real.cosh t) * Real.cosh (ν * t)
  let powerMean : ℝ → ℝ → ℝ → ℝ → ℝ := fun r weight x y =>
    if r = 0 then
      Real.rpow x weight * Real.rpow y (1 - weight)
    else
      Real.rpow (weight * Real.rpow x r + (1 - weight) * Real.rpow y r) (1 / r)
  ∃ p q ν : ℝ,
    0 ≤ p ∧ q < 0 ∧ |ν| < -(p / q) ∧
      ∀ x y weight : ℝ, 0 < x → 0 < y → x ≠ y → 0 < weight → weight < 1 →
        powerMean q weight (besselK ν x) (besselK ν y) <
          besselK ν (powerMean p weight x y)
