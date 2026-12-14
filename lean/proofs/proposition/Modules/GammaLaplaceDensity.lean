import Mathlib

open scoped BigOperators

noncomputable section

def gammaLaplaceKernel (s a : ℝ) : ℝ :=
  s / (Real.exp (s / a) - 1)

private theorem positive_denominator {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    0 < Real.exp (s / a) - 1 := by
  rw [sub_pos, Real.one_lt_exp_iff]
  positivity

theorem gamma_laplace_kernel_nonneg {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    0 ≤ gammaLaplaceKernel s a :=
  div_nonneg hs.le (positive_denominator hs ha).le

private theorem kernel_le_scaled {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) :
    gammaLaplaceKernel s a ≤ (a / b) * gammaLaplaceKernel s b := by
  have hb := ha.trans_le hab
  have hw0 : 0 ≤ a / b := by positivity
  have hw1 : 0 ≤ 1 - a / b := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  have hconv := convexOn_exp.2 (Set.mem_univ (s / a)) (Set.mem_univ (0 : ℝ))
    hw0 hw1 (show a / b + (1 - a / b) = 1 by ring)
  have heq : (a / b) * (s / a) = s / b := by
    field_simp
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one, heq] at hconv
  have hsub : Real.exp (s / b) - 1 ≤ (a / b) * (Real.exp (s / a) - 1) := by linarith
  unfold gammaLaplaceKernel
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (positive_denominator hs ha) (positive_denominator hs hb)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hsub hs.le]

theorem gamma_laplace_kernel_sum_le {ι : Type*} (T : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ T, 0 < x i) (hne : T.Nonempty) {s : ℝ} (hs : 0 < s) :
    (∑ i ∈ T, gammaLaplaceKernel s (x i)) ≤ gammaLaplaceKernel s (∑ i ∈ T, x i) := by
  let b := ∑ i ∈ T, x i
  have hb : 0 < b := Finset.sum_pos hx hne
  calc
    _ ≤ ∑ i ∈ T, (x i / b) * gammaLaplaceKernel s b :=
      Finset.sum_le_sum fun i hi => kernel_le_scaled hs (hx i hi)
        (Finset.single_le_sum (fun j hj => (hx j hj).le) hi)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div, show ∑ i ∈ T, x i = b by rfl,
        div_self hb.ne', one_mul]

def gammaLaplaceDensity {m n : ℕ} (entries : Fin m → Fin n → ℝ) (rho s : ℝ) : ℝ :=
  (∑ i : Fin m, gammaLaplaceKernel s (∑ j : Fin n, entries i j)) +
  (∑ j : Fin n, gammaLaplaceKernel s (∑ i : Fin m, entries i j)) -
  rho * (∑ i : Fin m, ∑ j : Fin n, gammaLaplaceKernel s (entries i j))

theorem gamma_laplace_density_nonneg {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {entries : Fin m → Fin n → ℝ} (he : ∀ i j, 0 < entries i j)
    {rho : ℝ} (hrho : rho ≤ 2) {s : ℝ} (hs : 0 < s) :
    0 ≤ gammaLaplaceDensity entries rho s := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  have row : (∑ i : Fin m, ∑ j : Fin n, gammaLaplaceKernel s (entries i j)) ≤
      ∑ i : Fin m, gammaLaplaceKernel s (∑ j : Fin n, entries i j) :=
    Finset.sum_le_sum fun i _ => gamma_laplace_kernel_sum_le _ (fun j _ => he i j) Finset.univ_nonempty hs
  have col : (∑ i : Fin m, ∑ j : Fin n, gammaLaplaceKernel s (entries i j)) ≤
      ∑ j : Fin n, gammaLaplaceKernel s (∑ i : Fin m, entries i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ =>
      gamma_laplace_kernel_sum_le _ (fun i _ => he i j) Finset.univ_nonempty hs
  have he0 : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, gammaLaplaceKernel s (entries i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => gamma_laplace_kernel_nonneg hs (he i j)
  unfold gammaLaplaceDensity
  nlinarith only [row, col, mul_le_mul_of_nonneg_right hrho he0]
