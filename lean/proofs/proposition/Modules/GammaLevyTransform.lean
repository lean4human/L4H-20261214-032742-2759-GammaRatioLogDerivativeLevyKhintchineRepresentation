import GammaLevyIntegrability

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

private theorem sum_log_term_bound {x : ℝ} (hx : 0 < x) {q : ℝ} (hq : 0 < q) :
    0 ≤ q⁻¹ - (q + x)⁻¹ ∧ q⁻¹ - (q + x)⁻¹ ≤ x * (q ^ 2)⁻¹ := by
  have hqx : 0 < q + x := by positivity
  have he : q⁻¹ - (q + x)⁻¹ = x / (q * (q + x)) := by
    field_simp
    ring
  rw [he]
  refine ⟨by positivity, ?_⟩
  rw [← div_eq_mul_inv]
  have ht : q ^ 2 ≤ q * (q + x) := by nlinarith
  exact div_le_div_of_nonneg_left hx.le (sq_pos_of_pos hq) ht

theorem gamma_shifted_digamma_sum_summable {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℕ => (((k : ℝ) + 1)⁻¹ - (((k : ℝ) + 1) + x)⁻¹)) := by
  have hs : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹) := by
    have hp := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    simpa only [one_div, Nat.cast_succ] using
      (summable_nat_add_iff (f := fun k : ℕ => 1 / ((k : ℝ) ^ 2)) 1).mpr hp
  exact Summable.of_nonneg_of_le
    (fun k => (sum_log_term_bound hx (by positivity : 0 < (k : ℝ) + 1)).1)
    (fun k => (sum_log_term_bound hx (by positivity : 0 < (k : ℝ) + 1)).2)
    (hs.mul_left x)

/-- The exponentiated difference kernel integrates to the shifted digamma difference. -/
theorem gamma_levy_kernel_transform {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (∫ s : ℝ in Ioi 0, (1 - Real.exp (-(t * s))) * gammaLevyKernel s a) =
      a * (∑' k : ℕ, (((k : ℝ) + 1)⁻¹ - (((k : ℝ) + 1) + a * t)⁻¹)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let q (k : ℕ) := ((k : ℝ) + 1) / a
  let F (k : ℕ) (s : ℝ) := Real.exp (-q k * s) - Real.exp (-(q k + t) * s)
  have qPos (k : ℕ) : 0 < q k := by dsimp [q]; positivity
  have qAddPos (k : ℕ) : 0 < q k + t := add_pos (qPos k) ht
  have expInt {r : ℝ} (hr : 0 < r) : Integrable (fun s : ℝ => Real.exp (-r * s)) μ :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0
  have Fint (k : ℕ) : Integrable (F k) μ := (expInt (qPos k)).sub (expInt (qAddPos k))
  have FintVal (k : ℕ) :
      ∫ s, F k s ∂μ = a * (((k : ℝ) + 1)⁻¹ - (((k : ℝ) + 1) + a * t)⁻¹) := by
    unfold F
    rw [integral_sub (expInt (qPos k)) (expInt (qAddPos k))]
    change ((∫ s : ℝ in Ioi 0, Real.exp (-q k * s)) -
      ∫ s : ℝ in Ioi 0, Real.exp (-(q k + t) * s)) = _
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (qPos k)) 0,
      integral_exp_mul_Ioi (neg_lt_zero.mpr (qAddPos k)) 0]
    have h1 : 0 < (k : ℝ) + 1 := by positivity
    have h2 : 0 < (k : ℝ) + 1 + a * t := by positivity
    simp only [mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg, one_div]
    dsimp [q]
    field_simp
  have Fnorm (k : ℕ) : (∫ s, ‖F k s‖ ∂μ) = ∫ s, F k s ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    have hF : 0 ≤ F k s := by
      dsimp [F]
      apply sub_nonneg.mpr
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg ht.le hs'.le]
    rw [Real.norm_eq_abs, abs_of_nonneg hF]
  have FnormSum : Summable (fun k : ℕ => ∫ s, ‖F k s‖ ∂μ) := by
    simp_rw [Fnorm, FintVal]
    exact (gamma_shifted_digamma_sum_summable (mul_pos ha ht)).mul_left _
  have point {s : ℝ} (hs : 0 < s) :
      (∑' k : ℕ, F k s) = (1 - Real.exp (-(t * s))) * gammaLevyKernel s a := by
    let z := Real.exp (-(s / a))
    have hz0 : 0 < z := Real.exp_pos _
    have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hs ha))
    have Fform (k : ℕ) : F k s = ((1 - Real.exp (-(t * s))) * z) * z ^ k := by
      have hx : -q k * s = -(s / a) + (k : ℝ) * -(s / a) := by dsimp [q]; ring
      have hy : -(q k + t) * s = -(t * s) + (-(s / a) + (k : ℝ) * -(s / a)) := by
        dsimp [q]
        ring
      unfold F
      rw [hx, hy, Real.exp_add (-(t * s)), Real.exp_add (-(s / a)), ← Real.exp_nat_mul]
      dsimp [z]
      ring
    simp_rw [Fform]
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (by rwa [abs_of_pos hz0])]
    have hzInv : z = (Real.exp (s / a))⁻¹ := Real.exp_neg _
    have hpos : 1 < Real.exp (s / a) := Real.one_lt_exp_iff.mpr (div_pos hs ha)
    unfold gammaLevyKernel
    rw [hzInv]
    field_simp
  calc
    _ = ∫ s, (∑' k : ℕ, F k s) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      exact (point hs).symm
    _ = ∑' k : ℕ, ∫ s, F k s ∂μ := (integral_tsum_of_summable_integral_norm Fint FnormSum).symm
    _ = _ := by
      simp only [FintVal, tsum_mul_left]
