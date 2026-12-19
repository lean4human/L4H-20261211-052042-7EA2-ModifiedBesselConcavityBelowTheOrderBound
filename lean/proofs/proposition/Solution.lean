import Mathlib
import Target

private lemma exp_neg_le_div_rpow {z α : ℝ} (hz : 0 < z) (hα : 0 < α) :
    Real.exp (-z) ≤ (α / z) ^ α := by
  have h1 : z / α ≤ Real.exp (z / α) := by
    linarith [Real.add_one_le_exp (z / α)]
  have h2 : (z / α) ^ α ≤ (Real.exp (z / α)) ^ α :=
    Real.rpow_le_rpow (div_nonneg hz.le hα.le) h1 hα.le
  have h3 : (Real.exp (z / α)) ^ α = Real.exp z := by
    rw [← Real.exp_mul, div_mul_cancel₀ _ hα.ne']
  rw [h3] at h2
  have h4 : 0 < (z / α) ^ α := Real.rpow_pos_of_pos (div_pos hz hα) α
  have h5 : (Real.exp z)⁻¹ ≤ ((z / α) ^ α)⁻¹ := inv_anti₀ h4 h2
  rw [← Real.exp_neg] at h5
  calc Real.exp (-z) ≤ ((z / α) ^ α)⁻¹ := h5
    _ = ((z / α)⁻¹) ^ α := by rw [Real.inv_rpow (div_nonneg hz.le hα.le)]
    _ = (α / z) ^ α := by rw [inv_div]

private lemma cosh_le_exp_abs (ν t : ℝ) (ht : 0 ≤ t) :
    Real.cosh (ν * t) ≤ Real.exp (|ν| * t) := by
  rw [Real.cosh_eq]
  have h1 : ν * t ≤ |ν| * t := mul_le_mul_of_nonneg_right (le_abs_self ν) ht
  have h2 : -(ν * t) ≤ |ν| * t := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_abs ν) ht
  linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]

private lemma exp_div_two_le_cosh (t : ℝ) : Real.exp t / 2 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-t)]

private lemma cosh_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.cosh t ≤ Real.exp t := by
  rw [Real.cosh_eq]
  have h : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma besselK_integrand_le {u ν α t : ℝ} (hu : 0 < u) (hα : 0 < α) (ht : 0 ≤ t) :
    Real.exp (-u * Real.cosh t) * Real.cosh (ν * t) ≤
      ((2 * α) ^ α * u ^ (-α)) * Real.exp (-(α - |ν|) * t) := by
  have hcosh1 : Real.exp t / 2 ≤ Real.cosh t := exp_div_two_le_cosh t
  have hexp1 : Real.exp (-u * Real.cosh t) ≤ Real.exp (-((u / 2) * Real.exp t)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hz : 0 < (u / 2) * Real.exp t := mul_pos (half_pos hu) (Real.exp_pos t)
  have hexp2 : Real.exp (-((u / 2) * Real.exp t)) ≤ (α / ((u / 2) * Real.exp t)) ^ α :=
    exp_neg_le_div_rpow hz hα
  have hsimp : (α / ((u / 2) * Real.exp t)) ^ α = (2 * α) ^ α * u ^ (-α) * Real.exp (-α * t) := by
    have hdiv : α / ((u / 2) * Real.exp t) = (2 * α / u) * Real.exp (-t) := by
      rw [Real.exp_neg]
      field_simp [hu.ne', (Real.exp_pos t).ne']
    rw [hdiv, Real.mul_rpow (div_nonneg (by positivity) hu.le) (Real.exp_pos _).le]
    rw [Real.div_rpow (by positivity) hu.le, div_eq_mul_inv, ← Real.rpow_neg hu.le, ← Real.exp_mul]
    congr 1
    congr 1
    ring
  have hcosh2 : Real.cosh (ν * t) ≤ Real.exp (|ν| * t) := cosh_le_exp_abs ν t ht
  have h1 : Real.exp (-u * Real.cosh t) * Real.cosh (ν * t) ≤
      ((2 * α) ^ α * u ^ (-α) * Real.exp (-α * t)) * Real.exp (|ν| * t) := by
    apply mul_le_mul (hexp1.trans (hexp2.trans hsimp.le)) hcosh2
    · exact (Real.cosh_pos _).le
    · positivity
  calc Real.exp (-u * Real.cosh t) * Real.cosh (ν * t)
      ≤ ((2 * α) ^ α * u ^ (-α) * Real.exp (-α * t)) * Real.exp (|ν| * t) := h1
    _ = ((2 * α) ^ α * u ^ (-α)) * (Real.exp (-α * t) * Real.exp (|ν| * t)) := by ring
    _ = ((2 * α) ^ α * u ^ (-α)) * Real.exp (-(α - |ν|) * t) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma besselK_integrable {u ν : ℝ} (hu : 0 < u) :
    MeasureTheory.IntegrableOn
      (fun t => Real.exp (-u * Real.cosh t) * Real.cosh (ν * t)) (Set.Ioi (0 : ℝ)) := by
  let α := |ν| + 1
  have hα : 0 < α := by positivity
  have hdom : MeasureTheory.IntegrableOn
      (fun t => ((2 * α) ^ α * u ^ (-α)) * Real.exp (-(α - |ν|) * t)) (Set.Ioi (0 : ℝ)) := by
    have h1 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-1 * t)) (Set.Ioi (0 : ℝ)) := by
      simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
    have h2 : (fun t : ℝ => ((2 * α) ^ α * u ^ (-α)) * Real.exp (-(α - |ν|) * t)) =
        (fun t : ℝ => ((2 * α) ^ α * u ^ (-α)) * Real.exp (-1 * t)) := by
      ext t; congr 2; simp [α]
    rw [h2]
    exact h1.const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)]
    exact besselK_integrand_le hu hα (le_of_lt ht)

private lemma besselK_upper {u ν α : ℝ} (hu : 0 < u) (hνα : |ν| < α) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-u * Real.cosh t) * Real.cosh (ν * t) ≤
      ((2 * α) ^ α / (α - |ν|)) * u ^ (-α) := by
  have hα : 0 < α := lt_of_le_of_lt (abs_nonneg ν) hνα
  have hc : 0 < α - |ν| := sub_pos.mpr hνα
  have hdom : MeasureTheory.IntegrableOn
      (fun t => ((2 * α) ^ α * u ^ (-α)) * Real.exp (-(α - |ν|) * t)) (Set.Ioi (0 : ℝ)) := by
    have h1 : MeasureTheory.IntegrableOn
        (fun t : ℝ => Real.exp (-(α - |ν|) * t)) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by linarith) (0 : ℝ)
    exact h1.const_mul _
  have hmono :
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-u * Real.cosh t) * Real.cosh (ν * t) ≤
        ∫ t in Set.Ioi (0 : ℝ), ((2 * α) ^ α * u ^ (-α)) * Real.exp (-(α - |ν|) * t) := by
    refine MeasureTheory.setIntegral_mono_on (besselK_integrable hu) hdom measurableSet_Ioi ?_
    intro t ht
    exact besselK_integrand_le hu hα (le_of_lt ht)
  have heval :
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α - |ν|) * t) = (α - |ν|)⁻¹ := by
    have h := integral_exp_mul_Ioi (a := -(α - |ν|)) (by linarith) (0 : ℝ)
    rw [h]
    simp only [mul_zero, Real.exp_zero]; field_simp [hc.ne']
  calc ∫ t in Set.Ioi (0 : ℝ), Real.exp (-u * Real.cosh t) * Real.cosh (ν * t)
      ≤ ∫ t in Set.Ioi (0 : ℝ), ((2 * α) ^ α * u ^ (-α)) * Real.exp (-(α - |ν|) * t) := hmono
    _ = ((2 * α) ^ α * u ^ (-α)) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α - |ν|) * t) :=
        MeasureTheory.integral_const_mul _ _
    _ = ((2 * α) ^ α * u ^ (-α)) * (α - |ν|)⁻¹ := by rw [heval]
    _ = ((2 * α) ^ α / (α - |ν|)) * u ^ (-α) := by ring

private lemma besselK_lower {u ν L : ℝ} (hu : 0 < u) (hL : 0 < L) :
    L * Real.exp (-u * Real.exp L) ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-u * Real.cosh t) * Real.cosh (ν * t) := by
  have hsub : Set.Ioc (0 : ℝ) L ⊆ Set.Ioi (0 : ℝ) := fun t ht => ht.1
  have h1 :
      ∫ t in Set.Ioc (0 : ℝ) L, Real.exp (-u * Real.exp L) ≤
        ∫ t in Set.Ioc (0 : ℝ) L, Real.exp (-u * Real.cosh t) * Real.cosh (ν * t) := by
    refine MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const (by simp))
      ((besselK_integrable hu).mono_set hsub) measurableSet_Ioc ?_
    intro t ht
    have hct : Real.cosh t ≤ Real.exp L :=
      (cosh_le_exp_of_nonneg (le_of_lt ht.1)).trans (Real.exp_le_exp.mpr ht.2)
    have hce : Real.exp (-u * Real.exp L) ≤ Real.exp (-u * Real.cosh t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hc1 : 1 ≤ Real.cosh (ν * t) := Real.one_le_cosh (ν * t)
    calc Real.exp (-u * Real.exp L) = Real.exp (-u * Real.exp L) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-u * Real.cosh t) * Real.cosh (ν * t) :=
          mul_le_mul hce hc1 zero_le_one (Real.exp_pos _).le
  have h2 :
      ∫ t in Set.Ioc (0 : ℝ) L, Real.exp (-u * Real.cosh t) * Real.cosh (ν * t) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-u * Real.cosh t) * Real.cosh (ν * t) := by
    refine MeasureTheory.setIntegral_mono_set (besselK_integrable hu) ?_ hsub.eventuallyLE
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t _
    exact mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  have hconst : ∫ t in Set.Ioc (0 : ℝ) L, Real.exp (-u * Real.exp L) = L * Real.exp (-u * Real.exp L) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    simp [MeasureTheory.Measure.real, Real.volume_Ioc, hL.le]
  linarith


theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro ⟨p, q, ν, hp0, hq0, hν, hineq⟩
  dsimp only at hineq
  set besselK : ℝ → ℝ → ℝ := fun ν u =>
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-u * Real.cosh t) * Real.cosh (ν * t)
  have hp : 0 < p := by
    have hpos : 0 < -(p / q) := lt_of_le_of_lt (abs_nonneg ν) hν
    have hneg : p / q < 0 := by linarith
    by_contra hle
    push Not at hle
    have : 0 ≤ p / q := div_nonneg_of_nonpos hle hq0.le
    linarith
  set α : ℝ := (|ν| + -(p / q)) / 2
  have hνα : |ν| < α := by dsimp [α]; linarith
  have hαpq : α < -(p / q) := by dsimp [α]; linarith
  have hα0 : 0 < α := lt_of_le_of_lt (abs_nonneg ν) hνα
  have hα_sub : 0 < α - |ν| := sub_pos.mpr hνα
  set C : ℝ := (2 * α) ^ α / (α - |ν|)
  have hC : 0 < C := div_pos (Real.rpow_pos_of_pos (by positivity) α) hα_sub
  set K1 : ℝ := besselK ν 1
  have hK1 : 0 < K1 := by
    have h := besselK_lower (u := 1) (ν := ν) (L := 1) one_pos one_pos
    have hexp : 0 < 1 * Real.exp (-1 * Real.exp 1) := by positivity
    exact lt_of_lt_of_le hexp h
  set δ : ℝ := -(1 / q) - α / p
  have hδ : 0 < δ := by
    have h1 : α / p < -(p / q) / p := div_lt_div_of_pos_right hαpq hp
    have h2 : -(p / q) / p = -(1 / q) := by field_simp [hp.ne', hq0.ne]
    dsimp [δ]; linarith
  set B : ℝ := (2 : ℝ) ^ (1 / q) * K1 / C
  have hB : 0 < B := div_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) hK1) hC
  set s : ℝ := min (1 / 4) ((B / 2) ^ (1 / δ))
  have hs0 : 0 < s := lt_min (by norm_num) (Real.rpow_pos_of_pos (half_pos hB) _)
  have hs_le : s ≤ 1 / 4 := min_le_left _ _
  have hs_pow : s ^ δ < B := by
    have h1 : s ≤ (B / 2) ^ (1 / δ) := min_le_right _ _
    have h2 : s ^ δ ≤ ((B / 2) ^ (1 / δ)) ^ δ := Real.rpow_le_rpow hs0.le h1 hδ.le
    rw [← Real.rpow_mul (half_pos hB).le, one_div_mul_cancel hδ.ne', Real.rpow_one] at h2
    linarith
  set w : ℝ := 1 - s
  have hw0 : 0 < w := by dsimp [w]; linarith
  have hw1 : w < 1 := by dsimp [w]; linarith
  set M : ℝ := max 1 (s ^ (1 / q) * K1)
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  set L : ℝ := M * Real.exp 1
  have hL : 0 < L := mul_pos hM (Real.exp_pos 1)
  set x : ℝ := Real.exp (-L)
  have hx0 : 0 < x := Real.exp_pos (-L)
  have hx_lt1 : x < 1 := by
    dsimp [x]
    rw [Real.exp_lt_one_iff]
    linarith
  have hx_ne1 : x ≠ 1 := ne_of_lt hx_lt1
  have hKx_ge : s ^ (1 / q) * K1 ≤ besselK ν x := by
    have h1 := besselK_lower (u := x) (ν := ν) (L := L) hx0 hL
    have hprod : x * Real.exp L = 1 := by
      dsimp [x]
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : L * Real.exp (-x * Real.exp L) = M := by
      rw [show -x * Real.exp L = -(x * Real.exp L) by ring, hprod]
      dsimp [L]
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [h2] at h1
    exact (le_max_right 1 _).trans h1
  have hKx_pos : 0 < besselK ν x :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hs0 _) hK1) hKx_ge
  have hKx_q : (besselK ν x) ^ q ≤ s * K1 ^ q := by
    have h1 : (besselK ν x) ^ q ≤ (s ^ (1 / q) * K1) ^ q :=
      Real.rpow_le_rpow_of_nonpos (mul_pos (Real.rpow_pos_of_pos hs0 _) hK1) hKx_ge hq0.le
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hs0 _).le hK1.le,
        ← Real.rpow_mul hs0.le, one_div_mul_cancel hq0.ne, Real.rpow_one] at h1
    exact h1
  have hsum_q : w * (besselK ν x) ^ q + (1 - w) * K1 ^ q ≤ (2 * s) * K1 ^ q := by
    have h1w : 1 - w = s := by dsimp [w]; ring
    rw [h1w]
    have hpos_q : 0 ≤ (besselK ν x) ^ q := (Real.rpow_pos_of_pos hKx_pos q).le
    have hle1 : w * (besselK ν x) ^ q ≤ 1 * (s * K1 ^ q) := by
      calc w * (besselK ν x) ^ q ≤ 1 * (besselK ν x) ^ q :=
            mul_le_mul_of_nonneg_right hw1.le hpos_q
        _ ≤ 1 * (s * K1 ^ q) := mul_le_mul_of_nonneg_left hKx_q zero_le_one
    linarith
  have hsum_q_pos : 0 < w * (besselK ν x) ^ q + (1 - w) * K1 ^ q := by
    have h1w : 1 - w = s := by dsimp [w]; ring
    rw [h1w]
    positivity
  have hpm_q_ge : (2 * s) ^ (1 / q) * K1 ≤
      (w * (besselK ν x) ^ q + (1 - w) * K1 ^ q) ^ (1 / q) := by
    have h1q : 1 / q ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hq0.le
    have h1 := Real.rpow_le_rpow_of_nonpos hsum_q_pos hsum_q h1q
    have h2 : ((2 * s) * K1 ^ q) ^ (1 / q) = (2 * s) ^ (1 / q) * K1 := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hK1 q).le,
          ← Real.rpow_mul hK1.le, mul_one_div_cancel hq0.ne, Real.rpow_one]
    linarith
  set mp : ℝ := (w * x ^ p + (1 - w) * (1 : ℝ) ^ p) ^ (1 / p)
  have hmp_gt : s ^ (1 / p) < mp := by
    have h1w : 1 - w = s := by dsimp [w]; ring
    have hlt : s < w * x ^ p + (1 - w) * (1 : ℝ) ^ p := by
      rw [h1w, Real.one_rpow, mul_one]
      have : 0 < w * x ^ p := mul_pos hw0 (Real.rpow_pos_of_pos hx0 p)
      linarith
    exact Real.rpow_lt_rpow hs0.le hlt (one_div_pos.mpr hp)
  have hmp_pos : 0 < mp := lt_trans (Real.rpow_pos_of_pos hs0 _) hmp_gt
  have hKmp_le : besselK ν mp ≤ C * s ^ (-α / p) := by
    have h1 : besselK ν mp ≤ C * mp ^ (-α) := besselK_upper hmp_pos hνα
    have h2 : mp ^ (-α) ≤ (s ^ (1 / p)) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hs0 _) hmp_gt.le (by linarith)
    have h3 : (s ^ (1 / p)) ^ (-α) = s ^ (-α / p) := by
      rw [← Real.rpow_mul hs0.le]
      congr 1
      ring
    rw [h3] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)
  have hsep : C * s ^ (-α / p) < (2 * s) ^ (1 / q) * K1 := by
    have h2s : (2 * s) ^ (1 / q) = (2 : ℝ) ^ (1 / q) * s ^ (1 / q) :=
      Real.mul_rpow two_pos.le hs0.le
    rw [h2s]
    have hmul : s ^ δ * C < (2 : ℝ) ^ (1 / q) * K1 := by
      have := mul_lt_mul_of_pos_right hs_pow hC
      rwa [div_mul_cancel₀ _ hC.ne'] at this
    have hexp_eq : s ^ (-α / p) = s ^ δ * s ^ (1 / q) := by
      rw [← Real.rpow_add hs0]
      congr 1
      dsimp [δ]
      ring
    rw [hexp_eq]
    have hs1q : 0 < s ^ (1 / q) := Real.rpow_pos_of_pos hs0 _
    calc C * (s ^ δ * s ^ (1 / q)) = (s ^ δ * C) * s ^ (1 / q) := by ring
      _ < ((2 : ℝ) ^ (1 / q) * K1) * s ^ (1 / q) := mul_lt_mul_of_pos_right hmul hs1q
      _ = (2 : ℝ) ^ (1 / q) * s ^ (1 / q) * K1 := by ring
  have hspec := hineq x 1 w hx0 one_pos hx_ne1 hw0 hw1
  simp only [hq0.ne, hp.ne', ↓reduceIte] at hspec
  change (w * (besselK ν x) ^ q + (1 - w) * K1 ^ q) ^ (1 / q) < besselK ν mp at hspec
  linarith
