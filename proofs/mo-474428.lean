import OMAStatements.S_mo_474428
import Mathlib

namespace OMA.P_mo_474428

open MeasureTheory Set

/-- The coefficient `(1-y)_n / n!`. -/
noncomputable def cf (y : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (1 - y) / (n.factorial : ℝ)

theorem choose_eq (a : ℝ) (n : ℕ) :
    Ring.choose (a + n - 1) n = (ascPochhammer ℝ n).eval a / (n.factorial : ℝ) := by
  have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h2
  rw [← Ring.multichoose_eq, ← h2,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]

/-- The binomial series of `(1-t)^(y-1)`. -/
theorem series (y t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun n => cf y n * t ^ n) ((1 - t) ^ (y - 1)) := by
  have H := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 - y)
  have habs : |t| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hmem : t ∈ Metric.eball (0:ℝ) 1 := by
    first
      | (rw [← ENNReal.coe_one, Metric.eball_coe, Metric.mem_ball, dist_zero_right,
          Real.norm_eq_abs, NNReal.coe_one]; exact habs)
      | simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using habs
  have h := H.hasSum hmem
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at h
  have hf : (fun n : ℕ => cf y n * t ^ n) =
      fun n : ℕ => Ring.choose (1 - y + (n:ℝ) - 1) n * t ^ n := by
    funext n
    rw [choose_eq, cf]
  have e1 : (1 - t) ^ (y - 1) = 1 / (1 - t) ^ (1 - y) := by
    rw [show y - 1 = -(1 - y) by ring, Real.rpow_neg (by linarith), one_div]
  rw [hf, e1]
  exact h

theorem cf_succ (y : ℝ) (n : ℕ) : cf y (n + 1) = cf y n * (((n:ℝ) + 1 - y) / ((n:ℝ) + 1)) := by
  unfold cf
  rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    div_mul_div_comm, mul_comm ((n.factorial : ℝ)) ((n:ℝ) + 1)]
  congr 1
  ring

/-- Telescoping bound. -/
theorem summable_cf (y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℕ => |cf y n| / ((n:ℝ) + 1)) := by
  have key : ∀ n : ℕ, ⌈y⌉₊ ≤ n →
      |cf y n| / ((n:ℝ) + 1) = (|cf y n| - |cf y (n + 1)|) / y := by
    intro n hn
    have hyn : y ≤ n := le_trans (Nat.le_ceil y) (by exact_mod_cast hn)
    have hn1 : (0:ℝ) < (n:ℝ) + 1 := by linarith
    have hpos : 0 ≤ ((n:ℝ) + 1 - y) / ((n:ℝ) + 1) := by
      apply div_nonneg <;> linarith
    rw [cf_succ, abs_mul, abs_of_nonneg hpos]
    rw [div_eq_div_iff hn1.ne' hy.ne']
    first
      | (rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hn1.ne']; ring)
      | (field_simp; ring)
      | field_simp
  rw [← summable_nat_add_iff ⌈y⌉₊]
  show Summable (fun n : ℕ => |cf y (n + ⌈y⌉₊)| / (((n + ⌈y⌉₊ : ℕ) : ℝ) + 1))
  apply summable_of_sum_range_le (c := |cf y ⌈y⌉₊| / y)
  · intro n
    have : (0:ℝ) ≤ ((n + ⌈y⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    exact div_nonneg (abs_nonneg _) (by linarith)
  · intro n
    have hterm : ∀ i ∈ Finset.range n, |cf y (i + ⌈y⌉₊)| / (((i + ⌈y⌉₊ : ℕ) : ℝ) + 1)
        = (|cf y (i + ⌈y⌉₊)| - |cf y (i + 1 + ⌈y⌉₊)|) / y := by
      intro i _
      rw [key (i + ⌈y⌉₊) (Nat.le_add_left _ i), Nat.add_right_comm]
    have htel := Finset.sum_range_sub' (fun i => |cf y (i + ⌈y⌉₊)|) n
    try simp only at htel
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, htel]
    apply (div_le_div_iff_of_pos_right hy).2
    try simp only [zero_add]
    linarith [abs_nonneg (cf y (n + ⌈y⌉₊))]

theorem summable_bound (a : ℝ) (ha : 0 < a) (y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℕ => |cf y n| / (a + n)) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((summable_cf y hy).mul_left (1 / a + 2))
  · have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    exact div_nonneg (abs_nonneg _) (by linarith)
  · have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 0 < a + n := by linarith
    have h2 : (0:ℝ) < n + 1 := by linarith
    have key : 1 / (a + n) ≤ (1 / a + 2) / ((n:ℝ) + 1) := by
      rw [div_le_div_iff₀ h1 h2]
      have e1 : 1 / a * a = 1 := one_div_mul_cancel ha.ne'
      have e : (1 / a + 2) * (a + n) = 1 / a * a + n / a + 2 * a + 2 * n := by ring
      rw [e, e1]
      have : 0 ≤ (n:ℝ) / a := div_nonneg hn ha.le
      linarith
    calc |cf y n| / (a + n) = |cf y n| * (1 / (a + n)) := by ring
      _ ≤ |cf y n| * ((1 / a + 2) / ((n:ℝ) + 1)) := mul_le_mul_of_nonneg_left key (abs_nonneg _)
      _ = (1 / a + 2) * (|cf y n| / ((n:ℝ) + 1)) := by ring

theorem beta_series (x : ℂ) (y : ℝ) (hx : 0 < x.re) (hy : 0 < y) :
    HasSum (fun n : ℕ => (cf y n : ℂ) / (x + n)) (Complex.betaIntegral x y) := by
  let F : ℕ → ℝ → ℂ := fun n t => (t : ℂ) ^ (x - 1) * ((cf y n * t ^ n : ℝ) : ℂ)
  have hFeq : ∀ n : ℕ, EqOn (F n) (fun t => (cf y n : ℂ) * (t : ℂ) ^ (x - 1 + n)) (Ioo 0 1) := by
    intro n t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.1.ne'
    simp only [F]
    rw [Complex.cpow_add _ _ ht0, Complex.cpow_natCast]
    push_cast
    ring
  have hre : ∀ n : ℕ, -1 < (x - 1 + n).re := by
    intro n
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hint : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioo (0:ℝ) 1)) := by
    intro n
    have h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (x - 1 + n)) (Ioo 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0:ℝ) ≤ 1)).1
        (intervalIntegral.intervalIntegrable_cpow' (hre n))).mono_set Ioo_subset_Ioc_self
    exact IntegrableOn.congr_fun (Integrable.const_mul h1 (cf y n : ℂ))
      (fun t ht => (hFeq n ht).symm) measurableSet_Ioo
  have hintF : ∀ n : ℕ, ∫ t in Ioo (0:ℝ) 1, F n t = (cf y n : ℂ) / (x + n) := by
    intro n
    have hxn : x + n ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at h'
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [setIntegral_congr_fun measurableSet_Ioo (hFeq n), integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
      integral_cpow (Or.inl (hre n)), show x - 1 + (n:ℂ) + 1 = x + n by ring,
      Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero, Complex.zero_cpow hxn]
    ring
  have hnormeq : ∀ n : ℕ, EqOn (fun t => ‖F n t‖)
      (fun t => |cf y n| * t ^ (x.re - 1 + n)) (Ioo 0 1) := by
    intro n t ht
    simp only [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_pow, abs_of_pos ht.1, Real.rpow_add ht.1, Real.rpow_natCast]
    simp only [Complex.sub_re, Complex.one_re]
    ring
  have hnormint : ∀ n : ℕ, ∫ t in Ioo (0:ℝ) 1, ‖F n t‖ = |cf y n| / (x.re + n) := by
    intro n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hr : -1 < x.re - 1 + n := by linarith
    have hpos : x.re + n ≠ 0 := (by linarith : 0 < x.re + n).ne'
    rw [setIntegral_congr_fun measurableSet_Ioo (hnormeq n), integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
      integral_rpow (Or.inl hr), show x.re - 1 + (n:ℝ) + 1 = x.re + n by ring,
      Real.one_rpow, Real.zero_rpow hpos]
    ring
  have hsum : Summable (fun n : ℕ => ∫ t in Ioo (0:ℝ) 1, ‖F n t‖) :=
    (summable_bound x.re hx y hy).congr (fun n => (hnormint n).symm)
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  have hval : ∫ t in Ioo (0:ℝ) 1, (∑' n, F n t) = Complex.betaIntegral x y := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    simp only [F]
    have h1 : (1 - (t:ℂ)) = ((1 - t : ℝ) : ℂ) := by
      first | norm_cast | simp | (push_cast; ring)
    have h2 : (y:ℂ) - 1 = ((y - 1 : ℝ) : ℂ) := by
      first | norm_cast | simp | (push_cast; ring)
    rw [h1, h2, ← Complex.ofReal_cpow (show (0:ℝ) ≤ 1 - t by linarith [ht.2]),
      ← (series y t ht.1.le ht.2).tsum_eq, Complex.ofReal_tsum, tsum_mul_left]
  rw [hval] at hS
  have hfun : (fun n : ℕ => (cf y n : ℂ) / (x + n)) = fun n => ∫ t in Ioo (0:ℝ) 1, F n t := by
    funext n
    rw [hintF n]
  rw [hfun]
  exact hS

end OMA.P_mo_474428

open OMA.P_mo_474428 in
theorem OMA.solution : type_of% @OMA.S_mo_474428.main := by
  intro x y hx hy
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hx (show 0 < (y:ℂ).re by simpa using hy)
  have hne : Complex.Gamma (x + y) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)
  rw [hG, mul_div_cancel_left₀ _ hne]
  convert beta_series x y hx hy using 1
  funext n
  rw [cf, Complex.ofReal_div, Complex.ofReal_natCast, div_div]
