import Target
import GammaLogFirst

open Filter MeasureTheory Set
open scoped BigOperators Topology

private noncomputable def gammaLogTerm (a t : ℝ) : ℝ := Real.log (Real.Gamma (1 + a * t))

private theorem levyFactor_bounds {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    0 ≤ 1 - Real.exp (-(t * s)) ∧ 1 - Real.exp (-(t * s)) ≤ t * s := by
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hs.le))
  have hl := Real.add_one_le_exp (-(t * s))
  exact ⟨sub_nonneg.mpr h, by linarith⟩

private theorem gammaKernel_integrable {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ => (1 - Real.exp (-(t * s))) * gammaLevyKernel s a) (Ioi 0) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hbase : Integrable (fun s : ℝ => gammaLaplaceKernel s a) μ :=
    gamma_kernel_integrable_unweighted ha
  change Integrable _ μ
  apply (hbase.const_mul t).mono'
  · exact (by unfold gammaLevyKernel; fun_prop :
      Measurable (fun s : ℝ => (1 - Real.exp (-(t * s))) * gammaLevyKernel s a)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hK : 0 ≤ gammaLevyKernel s a := by
      unfold gammaLevyKernel
      exact inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (div_nonneg hs.le ha.le)))
    obtain ⟨h0, h1⟩ := levyFactor_bounds ht hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hK)]
    calc
      (1 - Real.exp (-(t * s))) * gammaLevyKernel s a ≤ t * s * gammaLevyKernel s a :=
        mul_le_mul_of_nonneg_right h1 hK
      _ = t * gammaLaplaceKernel s a := by
        simp only [gammaLaplaceKernel, gammaLevyKernel, div_eq_mul_inv, mul_assoc]

theorem wishpool_solution : wishpool_target_prop := by
  intro m n hm hn entries he
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  let α : Fin m → ℝ := fun i => ∑ j : Fin n, entries i j
  let β : Fin n → ℝ := fun j => ∑ i : Fin m, entries i j
  let ratio (t : ℝ) : ℝ :=
    ((∏ i : Fin m, Real.Gamma (1 + α i * t)) *
       (∏ j : Fin n, Real.Gamma (1 + β j * t))) /
       (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + entries i j * t)) ^ 2
  let w := gammaLevyDensity entries
  let μ := volume.restrict (Ioi (0 : ℝ))
  let σ := μ.withDensity (fun s => ENNReal.ofReal (w s))
  let E (t s : ℝ) := 1 - Real.exp (-(t * s))
  change 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ (∀ s : ℝ, 0 < s → 0 ≤ w s) ∧
    (∫⁻ s : ℝ, ENNReal.ofReal (min 1 s) ∂σ) < ⊤ ∧
    ∀ t : ℝ, 0 < t → Integrable (E t) σ ∧
      HasDerivAt (fun u : ℝ => Real.log (ratio u))
        (0 + 0 * t + ∫ s : ℝ, E t s ∂σ) t
  have hα (i : Fin m) : 0 < α i :=
    Finset.sum_pos (fun j _ => he i j) Finset.univ_nonempty
  have hβ (j : Fin n) : 0 < β j :=
    Finset.sum_pos (fun i _ => he i j) Finset.univ_nonempty
  let L := gammaLogTerm
  let logSum (u : ℝ) : ℝ :=
    (∑ i : Fin m, L (α i) u) + (∑ j : Fin n, L (β j) u) -
      2 * (∑ i : Fin m, ∑ j : Fin n, L (entries i j) u)
  have eq_logSum (u : ℝ) (hu : 0 < u) : Real.log (ratio u) = logSum u := by
    have hp (a : ℝ) (ha : 0 < a) : 0 < Real.Gamma (1 + a * u) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hpr : 0 < ∏ i : Fin m, Real.Gamma (1 + α i * u) :=
      Finset.prod_pos fun i _ => hp _ (hα i)
    have hpc : 0 < ∏ j : Fin n, Real.Gamma (1 + β j * u) :=
      Finset.prod_pos fun j _ => hp _ (hβ j)
    have hpe (i : Fin m) : 0 < ∏ j : Fin n, Real.Gamma (1 + entries i j * u) :=
      Finset.prod_pos fun j _ => hp _ (he i j)
    have hpd : 0 < ∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + entries i j * u) :=
      Finset.prod_pos fun i _ => hpe i
    dsimp only [ratio, logSum, L, gammaLogTerm]
    have hsq : 0 < (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + entries i j * u)) ^ 2 :=
      pow_pos hpd 2
    rw [Real.log_div (mul_pos hpr hpc).ne' hsq.ne', Real.log_mul hpr.ne' hpc.ne',
      Real.log_pow, Nat.cast_ofNat, Real.log_prod (fun i _ => (hp _ (hα i)).ne'),
      Real.log_prod (fun j _ => (hp _ (hβ j)).ne'),
      Real.log_prod (fun i _ => (hpe i).ne')]
    simp_rw [Real.log_prod (fun j _ => (hp _ (he _ j)).ne')]
  refine ⟨le_rfl, le_rfl, fun s hs => gamma_levy_density_nonneg hm hn he hs,
    gamma_levy_measure_integrability hm hn he, fun t ht => ?_⟩
  have wMeas : Measurable w := gamma_levy_density_measurable entries
  have eMeas : Measurable (E t) := by unfold E; fun_prop
  have hμ : ∀ᵐ s ∂μ, 0 < s := ae_restrict_mem measurableSet_Ioi
  have hf : ∀ᵐ s ∂μ, ENNReal.ofReal (w s) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  constructor
  · rw [show σ = μ.withDensity (fun s => ENNReal.ofReal (w s)) by rfl,
      integrable_withDensity_iff wMeas.ennreal_ofReal hf]
    have hbase : Integrable (gammaLaplaceDensity entries 2) μ :=
      gamma_laplace_density_integrable_unweighted hm hn he 2
    apply (hbase.const_mul t).mono'
    · exact (eMeas.mul wMeas.ennreal_ofReal.ennreal_toReal).aestronglyMeasurable
    · filter_upwards [hμ] with s hs
      have hw := gamma_levy_density_nonneg hm hn he hs
      obtain ⟨h0, h1⟩ := levyFactor_bounds ht hs
      change ‖E t s * (ENNReal.ofReal (w s)).toReal‖ ≤ t * gammaLaplaceDensity entries 2 s
      rw [ENNReal.toReal_ofReal hw, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hw)]
      calc
        E t s * w s ≤ (t * s) * w s := mul_le_mul_of_nonneg_right h1 hw
        _ = t * gammaLaplaceDensity entries 2 s := by
          rw [← gamma_levy_density_scaled]
          ring
  let J (a : ℝ) : ℝ := ∫ s : ℝ in Ioi 0, E t s * gammaLevyKernel s a
  let D (a : ℝ) : ℝ := -Real.eulerMascheroniConstant * a + J a
  let v := (∑ i : Fin m, J (α i)) + (∑ j : Fin n, J (β j)) -
    2 * (∑ i : Fin m, ∑ j : Fin n, J (entries i j))
  have deriv_logSum : HasDerivAt logSum v t := by
    have dTerm (a : ℝ) (ha : 0 < a) : HasDerivAt (L a) (D a) t :=
      affine_log_gamma_levy_derivative ha ht
    have row := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m))) (fun i _ => dTerm _ (hα i))
    have col := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun j _ => dTerm _ (hβ j))
    have entry (i : Fin m) :=
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) (fun j _ => dTerm _ (he i j))
    have total := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m))) (fun i _ => entry i)
    have cancel : (∑ i : Fin m, D (α i)) + (∑ j : Fin n, D (β j)) -
        2 * (∑ i : Fin m, ∑ j : Fin n, D (entries i j)) = v := by
      dsimp only [D, v]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum : (∑ j : Fin n, β j) = ∑ i : Fin m, α i := by
        dsimp only [α, β]
        exact Finset.sum_comm
      rw [hsum]
      dsimp only [α]
      ring
    rw [← cancel]
    exact (row.add col).sub (total.const_mul 2)
  have eqAt : (fun u => Real.log (ratio u)) =ᶠ[𝓝 t] logSum := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact eq_logSum u hu
  have hDeriv := deriv_logSum.congr_of_eventuallyEq eqAt
  have hValue : v = ∫ s, E t s ∂σ := by
    rw [show σ = μ.withDensity (fun s => ENNReal.ofReal (w s)) by rfl,
      integral_withDensity_eq_integral_toReal_smul wMeas.ennreal_ofReal (by simp)]
    trans ∫ s, E t s * w s ∂μ
    · let K (a s : ℝ) := E t s * gammaLevyKernel s a
      have row (i : Fin m) : Integrable (K (α i)) μ := gammaKernel_integrable (hα i) ht
      have col (j : Fin n) : Integrable (K (β j)) μ := gammaKernel_integrable (hβ j) ht
      have entry (i : Fin m) (j : Fin n) : Integrable (K (entries i j)) μ :=
        gammaKernel_integrable (he i j) ht
      have rows : Integrable (fun s => ∑ i : Fin m, K (α i) s) μ :=
        integrable_finsetSum _ fun i _ => row i
      have cols : Integrable (fun s => ∑ j : Fin n, K (β j) s) μ :=
        integrable_finsetSum _ fun j _ => col j
      have across (i : Fin m) : Integrable (fun s => ∑ j : Fin n, K (entries i j) s) μ :=
        integrable_finsetSum _ fun j _ => entry i j
      have allEntries : Integrable (fun s => ∑ i : Fin m, ∑ j : Fin n, K (entries i j) s) μ :=
        integrable_finsetSum _ fun i _ => across i
      have eqK (s : ℝ) :
          E t s * w s = (∑ i : Fin m, K (α i) s) + (∑ j : Fin n, K (β j) s) -
            2 * (∑ i : Fin m, ∑ j : Fin n, K (entries i j) s) := by
        dsimp [w, gammaLevyDensity, K, α, β]
        simp only [← Finset.mul_sum]
        ring
      simp_rw [eqK]
      have hs := integral_sub (rows.add cols) (allEntries.const_mul 2)
      simp only [Pi.add_apply] at hs
      rw [hs, integral_add rows cols,
        integral_finsetSum _ (fun i _ => row i), integral_finsetSum _ (fun j _ => col j),
        integral_const_mul, integral_finsetSum _ (fun i _ => across i)]
      simp_rw [integral_finsetSum _ (fun j _ => entry _ j)]
      rfl
    · apply integral_congr_ae
      filter_upwards [hμ] with s hs
      rw [ENNReal.toReal_ofReal (gamma_levy_density_nonneg hm hn he hs)]
      change E t s * w s = gammaLevyDensity entries s * E t s
      exact mul_comm _ _

  simpa only [zero_mul, zero_add, hValue] using hDeriv
