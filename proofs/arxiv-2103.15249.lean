import OMAStatements.S_arxiv_2103_15249
import Mathlib

namespace OMA.P_arxiv_2103_15249

open Real

/-- Jordan type bound: on [0, pi], (pi/2 - t)^2 is at most (pi^2/4) cos^2 t. -/
theorem key (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) : (π / 2 - θ) ^ 2 ≤ π ^ 2 / 4 * cos θ ^ 2 := by
  have hpi := pi_pos
  have hk : 2 * |π / 2 - θ| ≤ π * |cos θ| := by
    rcases le_total 0 (π / 2 - θ) with hu | hu
    · have h := mul_le_sin hu (by linarith)
      rw [sin_pi_div_two_sub, div_mul_eq_mul_div, div_le_iff₀ hpi] at h
      rw [abs_of_nonneg hu]
      nlinarith [le_abs_self (cos θ)]
    · have h := mul_le_sin (x := θ - π / 2) (by linarith) (by linarith)
      rw [sin_sub_pi_div_two, div_mul_eq_mul_div, div_le_iff₀ hpi] at h
      rw [abs_of_nonpos hu]
      nlinarith [neg_le_abs (cos θ)]
  have h2 := pow_le_pow_left₀ (by positivity) hk 2
  rw [mul_pow, mul_pow, sq_abs, sq_abs] at h2
  linarith

theorem low (n : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    cos θ ^ 2 * sin θ ^ n / (4 * π ^ 2) ≤ ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ n := by
  have hs : 0 ≤ sin θ ^ n := pow_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 h1) n
  have hc : cos θ ^ 2 ≤ (π / 2 - θ) ^ 2 := by
    rw [← sin_pi_div_two_sub]; exact sin_sq_le_sq
  have e : ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ n =
      (π / 2 - θ) ^ 2 * sin θ ^ n / (4 * π ^ 2) := by
    ring
  rw [e]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hs) (by positivity)

theorem up (n : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ n ≤ cos θ ^ 2 * sin θ ^ n / 16 := by
  have hpi := pi_pos
  have hs : 0 ≤ sin θ ^ n := pow_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 h1) n
  have hc := key θ h0 h1
  have e : ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ n =
      (π / 2 - θ) ^ 2 * sin θ ^ n / (4 * π ^ 2) := by
    ring
  have e2 : cos θ ^ 2 * sin θ ^ n / 16 = (π ^ 2 / 4 * cos θ ^ 2) * sin θ ^ n / (4 * π ^ 2) := by
    field_simp
    ring
  rw [e, e2]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hs) (by positivity)

end OMA.P_arxiv_2103_15249

open OMA.P_arxiv_2103_15249 Real intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15249.main := by
  intro d hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  rw [show n + 2 - 2 = n by omega]
  push_cast
  have hpi := pi_pos
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  have hZ : 0 < ∫ θ in (0)..π, sin θ ^ n := integral_sin_pow_pos n
  have h2 : ∫ θ in (0)..π, sin θ ^ (n + 2) =
      (n + 1) / (n + 2) * ∫ θ in (0)..π, sin θ ^ n := by
    rw [integral_sin_pow]; simp
  have hC : ∫ θ in (0)..π, cos θ ^ 2 * sin θ ^ n = (∫ θ in (0)..π, sin θ ^ n) / (n + 2) := by
    have e : (fun θ => cos θ ^ 2 * sin θ ^ n) = fun θ => sin θ ^ n - sin θ ^ (n + 2) := by
      funext θ; rw [cos_sq']; ring
    rw [e, integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), h2]
    field_simp <;> ring
  have i1 : IntervalIntegrable (fun θ => ((π / 2 - θ) / (2 * π)) ^ 2 * sin θ ^ n)
      MeasureTheory.volume 0 π := Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun θ => cos θ ^ 2 * sin θ ^ n / (4 * π ^ 2))
      MeasureTheory.volume 0 π := Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun θ => cos θ ^ 2 * sin θ ^ n / 16)
      MeasureTheory.volume 0 π := Continuous.intervalIntegrable (by fun_prop) _ _
  have hlow := integral_mono_on hpi.le i2 i1 (fun θ hθ => low n θ hθ.1 hθ.2)
  have hup := integral_mono_on hpi.le i1 i3 (fun θ hθ => up n θ hθ.1 hθ.2)
  rw [integral_div, hC] at hlow hup
  constructor
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hZ]
    calc 1 / (4 * π ^ 2 * ((n : ℝ) + 2)) * ∫ θ in (0)..π, sin θ ^ n
        = (∫ θ in (0)..π, sin θ ^ n) / (n + 2) / (4 * π ^ 2) := by field_simp
      _ ≤ _ := hlow
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hZ]
    calc _ ≤ (∫ θ in (0)..π, sin θ ^ n) / (n + 2) / 16 := hup
      _ = 1 / (16 * ((n : ℝ) + 2)) * ∫ θ in (0)..π, sin θ ^ n := by field_simp
