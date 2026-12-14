import GammaLaplaceDensity

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

private theorem gamma_kernel_exp_bound {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    gammaLaplaceKernel s a ≤ (2 * a) * Real.exp (-(s / (2 * a))) := by
  let x := s / (2 * a)
  have hx : 0 < x := by dsimp [x]; positivity
  have hArg : s / a = x + x := by dsimp [x]; ring
  have hE : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have hB : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hM : x * Real.exp x ≤ Real.exp (s / a) - 1 := by
    rw [hArg, Real.exp_add]
    nlinarith only [mul_le_mul_of_nonneg_right hB (Real.exp_pos x).le, hE]
  have hD : 0 < Real.exp (s / a) - 1 := by
    rw [sub_pos, Real.one_lt_exp_iff]
    positivity
  unfold gammaLaplaceKernel
  change s / (Real.exp (s / a) - 1) ≤ (2 * a) * Real.exp (-x)
  refine (div_le_div_of_nonneg_left hs.le (mul_pos hx (Real.exp_pos x)) hM).trans ?_
  rw [Real.exp_neg]
  have hden : 0 < (2 * a : ℝ) := by positivity
  field_simp [ne_of_gt hs, ne_of_gt hden, Real.exp_ne_zero]
  have hxEq : x * (2 * a) = s := div_mul_cancel₀ _ hden.ne'
  nlinarith only [hxEq]

theorem gamma_kernel_integrable_unweighted {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => gammaLaplaceKernel s a) (Ioi 0) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hexp : Integrable (fun s : ℝ => Real.exp (-(s / (2 * a)))) μ := by
    have hneg : -(2 * a : ℝ)⁻¹ < 0 := neg_lt_zero.mpr (by positivity)
    simpa [μ, IntegrableOn, neg_mul, div_eq_mul_inv, mul_comm] using
      integrableOn_exp_mul_Ioi hneg 0
  change Integrable _ μ
  apply (hexp.const_mul (2 * a)).mono'
  · exact (by unfold gammaLaplaceKernel; fun_prop :
      Measurable (fun s : ℝ => gammaLaplaceKernel s a)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (gamma_laplace_kernel_nonneg hs ha)]
    exact gamma_kernel_exp_bound ha hs

/-- The positive kernel without its factor s. -/
def gammaLevyKernel (s a : ℝ) : ℝ := (Real.exp (s / a) - 1)⁻¹

def gammaLevyDensity {m n : ℕ} (entries : Fin m → Fin n → ℝ) (s : ℝ) : ℝ :=
  (∑ i : Fin m, gammaLevyKernel s (∑ j : Fin n, entries i j)) +
  (∑ j : Fin n, gammaLevyKernel s (∑ i : Fin m, entries i j)) -
  2 * (∑ i : Fin m, ∑ j : Fin n, gammaLevyKernel s (entries i j))

theorem gamma_levy_density_measurable {m n : ℕ} (entries : Fin m → Fin n → ℝ) :
    Measurable (gammaLevyDensity entries) := by
  unfold gammaLevyDensity gammaLevyKernel
  fun_prop

theorem gamma_levy_density_scaled {m n : ℕ} (entries : Fin m → Fin n → ℝ) (s : ℝ) :
    s * gammaLevyDensity entries s = gammaLaplaceDensity entries 2 s := by
  unfold gammaLevyDensity gammaLaplaceDensity gammaLevyKernel gammaLaplaceKernel
  simp only [div_eq_mul_inv, ← Finset.mul_sum]
  ring

theorem gamma_levy_density_nonneg {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {entries : Fin m → Fin n → ℝ} (he : ∀ i j, 0 < entries i j)
    {s : ℝ} (hs : 0 < s) :
    0 ≤ gammaLevyDensity entries s := by
  have h := gamma_laplace_density_nonneg hm hn he (rho := 2) le_rfl hs
  rw [← gamma_levy_density_scaled] at h
  exact nonneg_of_mul_nonneg_right h hs

theorem gamma_laplace_density_integrable_unweighted {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {entries : Fin m → Fin n → ℝ} (he : ∀ i j, 0 < entries i j) (rho : ℝ) :
    IntegrableOn (gammaLaplaceDensity entries rho) (Ioi 0) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  let μ := volume.restrict (Ioi (0 : ℝ))
  have row (i : Fin m) : 0 < ∑ j : Fin n, entries i j :=
    Finset.sum_pos (fun j _ => he i j) Finset.univ_nonempty
  have col (j : Fin n) : 0 < ∑ i : Fin m, entries i j :=
    Finset.sum_pos (fun i _ => he i j) Finset.univ_nonempty
  have rInt : Integrable (fun s => ∑ i : Fin m, gammaLaplaceKernel s (∑ j : Fin n, entries i j)) μ :=
    integrable_finsetSum _ fun i _ => gamma_kernel_integrable_unweighted (row i)
  have cInt : Integrable (fun s => ∑ j : Fin n, gammaLaplaceKernel s (∑ i : Fin m, entries i j)) μ :=
    integrable_finsetSum _ fun j _ => gamma_kernel_integrable_unweighted (col j)
  have eInt : Integrable (fun s => ∑ i : Fin m, ∑ j : Fin n, gammaLaplaceKernel s (entries i j)) μ :=
    integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => gamma_kernel_integrable_unweighted (he i j)
  exact (rInt.add cInt).sub (eInt.const_mul rho)

theorem gamma_levy_measure_integrability {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {entries : Fin m → Fin n → ℝ} (he : ∀ i j, 0 < entries i j) :
    let σ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun s => ENNReal.ofReal (gammaLevyDensity entries s))
    (∫⁻ s : ℝ, ENNReal.ofReal (min 1 s) ∂σ) < ⊤ := by
  intro σ
  let μ := volume.restrict (Ioi (0 : ℝ))
  let w := gammaLevyDensity entries
  have hew := gamma_levy_density_measurable entries
  have hshape : σ = μ.withDensity (fun s => ENNReal.ofReal (w s)) := rfl
  rw [hshape, lintegral_withDensity_eq_lintegral_mul μ hew.ennreal_ofReal (by fun_prop)]
  have hbase : Integrable (gammaLaplaceDensity entries 2) μ :=
    gamma_laplace_density_integrable_unweighted hm hn he 2
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hbase.2
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
  have hwp : 0 ≤ w s := gamma_levy_density_nonneg hm hn he hs
  change ENNReal.ofReal (w s) * ENNReal.ofReal (min 1 s) ≤ ‖gammaLaplaceDensity entries 2 s‖ₑ
  rw [← ENNReal.ofReal_mul hwp, mul_comm]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) hwp)).trans ?_
  rw [gamma_levy_density_scaled]
  exact Real.ofReal_le_enorm _
