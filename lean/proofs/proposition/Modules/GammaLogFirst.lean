import GammaLevyTransform

open Filter Set
open scoped BigOperators Topology

noncomputable section

private def logGammaTerm (k : ℕ) (x : ℝ) : ℝ :=
  ((k : ℝ) + 1)⁻¹ - (x + ((k : ℝ) + 1))⁻¹

private def logGammaFirst (x : ℝ) : ℝ :=
  -Real.eulerMascheroniConstant - x⁻¹ + (∑' k, logGammaTerm k x)

private def logGammaApprox (n : ℕ) (x : ℝ) : ℝ :=
  (Real.log n - harmonic n) - x⁻¹ + ∑ k ∈ Finset.range n, logGammaTerm k x

private theorem norm_log_gamma_term {x M : ℝ} (hx : 0 < x) (hM : x < M) (k : ℕ) :
    ‖logGammaTerm k x‖ ≤ M * (((k : ℝ) + 1) ^ 2)⁻¹ := by
  let a := (k : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hax : 0 < x + a := add_pos hx ha
  have hterm : logGammaTerm k x = x / (a * (x + a)) := by
    unfold logGammaTerm
    change a⁻¹ - (x + a)⁻¹ = _
    field_simp
    ring
  rw [hterm, Real.norm_eq_abs, abs_of_pos (div_pos hx (mul_pos ha hax)), ← div_eq_mul_inv]
  have hcompare : a ^ 2 ≤ a * (x + a) := by nlinarith
  refine (div_le_div_of_nonneg_left hx.le (sq_pos_of_pos ha) hcompare).trans ?_
  exact div_le_div_of_nonneg_right hM.le (by positivity)

private theorem summable_square_inv :
    Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹) := by
  have h : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff (f := fun k : ℕ =>
    ((k : ℝ) ^ 2)⁻¹) 1).mpr h

private theorem log_gamma_approx_derivative {x : ℝ} (hx : 0 < x) (n : ℕ) :
    HasDerivAt (fun y => Real.BohrMollerup.logGammaSeq y n) (logGammaApprox n x) x := by
  have hpart (k : ℕ) :
      HasDerivAt (fun y : ℝ => Real.log (y + k)) ((x + k)⁻¹) x := by
    simpa only [id_eq, one_div] using
      (hasDerivAt_id x |>.add_const (k : ℝ)).log (by positivity : x + (k : ℝ) ≠ 0)
  have hsum := HasDerivAt.fun_sum (u := Finset.range (n + 1)) (fun k _ => hpart k)
  have h := ((hasDerivAt_id x).mul_const (Real.log n)).add_const (Real.log (n.factorial : ℝ))
  have heq : Real.log n - ∑ k ∈ Finset.range (n + 1), (x + k)⁻¹ = logGammaApprox n x := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
    unfold logGammaApprox logGammaTerm harmonic
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
      Nat.cast_add, Nat.cast_one, Finset.sum_sub_distrib]
    ring
  have hsum' := h.sub hsum
  rw [one_mul, heq] at hsum'
  exact hsum'

private theorem log_gamma_first_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => Real.log (Real.Gamma y)) (logGammaFirst x) x := by
  let M := x + 1
  let U := Ioo 0 M
  have hxU : x ∈ U := ⟨hx, by dsimp [M]; linarith⟩
  have hunifTerms : TendstoUniformlyOn (fun n y => ∑ k ∈ Finset.range n, logGammaTerm k y)
      (fun y => ∑' k, logGammaTerm k y) atTop U :=
    tendstoUniformlyOn_tsum_nat (summable_square_inv.mul_left M)
      fun k y hy => norm_log_gamma_term hy.1 hy.2 k
  have hconst : Tendsto (fun n : ℕ => Real.log n - harmonic n) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    simpa only [neg_sub] using Real.tendsto_harmonic_sub_log.neg
  have hconstU := hconst.tendstoUniformlyOn_const U
  have hinv : TendstoUniformlyOn (fun _ : ℕ => fun y : ℝ => y⁻¹) (fun y => y⁻¹) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε
  have hunif : TendstoUniformlyOn logGammaApprox logGammaFirst atTop U := by
    exact (hconstU.sub hinv).add hunifTerms
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif
    (Eventually.of_forall fun n y hy => log_gamma_approx_derivative hy.1 n)
    (fun y hy => Real.BohrMollerup.tendsto_log_gamma hy.1) hxU

private theorem tel_sum (v : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (v k - v (k + 1))) = v 0 - v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem shifted_log_gamma_first {x : ℝ} (hx : 0 < x) :
    logGammaFirst (1 + x) =
      -Real.eulerMascheroniConstant + (∑' k : ℕ, (((k : ℝ) + 1)⁻¹ - (((k : ℝ) + 1) + x)⁻¹)) := by
  let f (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹ - (((k : ℝ) + 1) + x)⁻¹
  let g (k : ℕ) := logGammaTerm k (1 + x)
  let v (k : ℕ) := (((k : ℝ) + 1) + x)⁻¹
  have hf : Summable f := gamma_shifted_digamma_sum_summable hx
  have hg : Summable g := by
    apply (summable_square_inv.mul_left ((1 + x) + 1)).of_norm_bounded
    intro k
    exact norm_log_gamma_term (by positivity : 0 < 1 + x) (by linarith) k
  have hv0 : Tendsto v atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ => ((k : ℝ) + 1) + x) atTop atTop :=
      tendsto_atTop_mono (fun k => by linarith) tendsto_natCast_atTop_atTop
    exact h.inv_tendsto_atTop
  have diff (k : ℕ) : g k - f k = v k - v (k + 1) := by
    dsimp [f, g, v, logGammaTerm]
    rw [show 1 + x + ((k : ℝ) + 1) = (↑(k + 1) + 1 + x : ℝ) by push_cast; ring]
    ring
  have hlim : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (g k - f k)) atTop (𝓝 (v 0)) := by
    simp_rw [diff, tel_sum]
    simpa using (tendsto_const_nhds (x := v 0)).sub hv0
  have hs := (hg.sub hf).hasSum.tendsto_sum_nat
  have heq := tendsto_nhds_unique hs hlim
  rw [hg.tsum_sub hf] at heq
  change -Real.eulerMascheroniConstant - (1 + x)⁻¹ + (∑' k, g k) =
    -Real.eulerMascheroniConstant + (∑' k, f k)
  dsimp [v] at heq
  simp only [Nat.cast_zero, zero_add] at heq
  linarith only [heq]

/-- First derivative of an affine log Gamma term, isolating the Euler–Mascheroni term. -/
theorem affine_log_gamma_levy_derivative {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun u => Real.log (Real.Gamma (1 + a * u)))
      ((-Real.eulerMascheroniConstant) * a +
        ∫ s : ℝ in Ioi 0, (1 - Real.exp (-(t * s))) * gammaLevyKernel s a) t := by
  have hlin : HasDerivAt (fun u : ℝ => 1 + a * u) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).const_add 1
  have h := (log_gamma_first_derivative (show 0 < 1 + a * t by positivity)).comp t hlin
  convert h using 1
  · rfl
  rw [gamma_levy_kernel_transform ha ht, shifted_log_gamma_first (mul_pos ha ht)]
  ring
