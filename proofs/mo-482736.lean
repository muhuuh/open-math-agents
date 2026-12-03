import OMAStatements.S_mo_482736
import Mathlib

namespace OMA.P_mo_482736

open OMA.S_mo_482736

/-- Integer characterization of the Pisot condition. -/
theorem pisot_iff (a b : ℤ) : IsPisot2 a b ↔ a ≤ b ∧ b ≤ -a - 2 := by
  constructor
  · rintro ⟨x₁, x₂, h1, h2, hz⟩
    have hre : |x₂.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm x₂) h2
    have hre' := abs_lt.1 hre
    have e1 : ((1 + a + b : ℤ) : ℝ) = (1 - x₁) * (1 - x₂.re) := by
      have h := congrArg Complex.re (hz 1)
      simp only [one_pow, mul_one, Complex.add_re, Complex.one_re, Complex.intCast_re,
        Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.one_im,
        Complex.ofReal_im] at h
      push_cast
      linear_combination h
    have e2 : ((1 - a + b : ℤ) : ℝ) = (-1 - x₁) * (-1 - x₂.re) := by
      have h := congrArg Complex.re (hz (-1))
      simp only [neg_one_sq, mul_neg, mul_one, Complex.add_re,
        Complex.neg_re, Complex.one_re, Complex.intCast_re, Complex.mul_re, Complex.sub_re,
        Complex.ofReal_re, Complex.sub_im, Complex.neg_im, Complex.one_im,
        Complex.ofReal_im] at h
      push_cast
      linear_combination h
    have h3 : ((1 + a + b : ℤ) : ℝ) < 0 := by
      rw [e1]
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have h4 : (0 : ℝ) < ((1 - a + b : ℤ) : ℝ) := by
      rw [e2]
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have h3' : 1 + a + b < 0 := by exact_mod_cast h3
    have h4' : 0 < 1 - a + b := by exact_mod_cast h4
    constructor <;> omega
  · rintro ⟨hab, hb⟩
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hb' : (b : ℝ) ≤ -a - 2 := by exact_mod_cast hb
    have hD : (0 : ℝ) ≤ (a : ℝ) ^ 2 - 4 * b := by nlinarith [sq_nonneg ((a : ℝ) + 2)]
    set s : ℝ := Real.sqrt ((a : ℝ) ^ 2 - 4 * b) with hs_def
    have hs : s ^ 2 = (a : ℝ) ^ 2 - 4 * b := Real.sq_sqrt hD
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    refine ⟨(-a + s) / 2, (((-a - s) / 2 : ℝ) : ℂ), ?_, ?_, ?_⟩
    · nlinarith [hs, hs0, sq_nonneg ((a : ℝ) + 2)]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor
      · nlinarith [hs, hs0, sq_nonneg ((a : ℝ) + 2)]
      · nlinarith [hs, hs0, sq_nonneg ((a : ℝ) + 2)]
    · intro z
      have hc : ((s ^ 2 : ℝ) : ℂ) = (((a : ℝ) ^ 2 - 4 * b : ℝ) : ℂ) := by rw [hs]
      push_cast at hc ⊢
      linear_combination (1 / 4 : ℂ) * hc

/-- Sum of the first `n` odd numbers. -/
theorem sum_odd (n : ℕ) : ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The counted pairs, listed column by column. -/
def F (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (M - 1)).biUnion fun k =>
    (Finset.range (2 * k + 1)).image fun j : ℕ => (-(k : ℤ) - 1, -(k : ℤ) - 1 + (j : ℤ))

theorem card_F (M : ℕ) : (F M).card = (M - 1) ^ 2 := by
  unfold F
  rw [Finset.card_biUnion]
  · rw [← sum_odd (M - 1)]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hinj : Function.Injective
        (fun j : ℕ => (-(k : ℤ) - 1, -(k : ℤ) - 1 + (j : ℤ))) := by
      intro j1 j2 h
      simp only [Prod.mk.injEq] at h
      omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro x _ y _ hxy
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨j1, _, h1⟩ := Finset.mem_image.1 hp1
    obtain ⟨j2, _, h2⟩ := Finset.mem_image.1 hp2
    have h := h1.trans h2.symm
    simp only [Prod.mk.injEq] at h
    omega

theorem set_eq (M : ℕ) :
    {p : ℤ × ℤ | |p.1| < (M : ℤ) ∧ |p.2| < (M : ℤ) ∧ IsPisot2 p.1 p.2} = ↑(F M) := by
  ext ⟨a, b⟩
  simp only [Set.mem_setOf_eq, Finset.mem_coe, pisot_iff, abs_lt, F, Finset.mem_biUnion,
    Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    exact ⟨(-a - 1).toNat, by omega, (b - a).toNat, by omega, by omega, by omega⟩
  · rintro ⟨k, hk, j, hj, h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

theorem ncard_eq (M : ℕ) :
    Set.ncard {p : ℤ × ℤ | |p.1| < (M : ℤ) ∧ |p.2| < (M : ℤ) ∧ IsPisot2 p.1 p.2} =
      (M - 1) ^ 2 := by
  rw [set_eq, Set.ncard_coe_finset, card_F]

end OMA.P_mo_482736

open OMA.P_mo_482736 in
theorem OMA.solution : type_of% @OMA.S_mo_482736.main := by
  have h1 : Filter.Tendsto (fun M : ℕ => 1 / (M : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto (fun M : ℕ => ((1 - 1 / (M : ℝ)) / (2 - 1 / (M : ℝ))) ^ 2)
      Filter.atTop (nhds (((1 - 0) / (2 - 0)) ^ 2)) :=
    ((tendsto_const_nhds.sub h1).div (tendsto_const_nhds.sub h1) (by norm_num)).pow 2
  have hval : (((1 : ℝ) - 0) / (2 - 0)) ^ 2 = 1 / 4 := by norm_num
  rw [hval] at h2
  refine h2.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun M hM => ?_⟩
  rw [ncard_eq M]
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hc : (((M - 1) ^ 2 : ℕ) : ℝ) = ((M : ℝ) - 1) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_sub hM, Nat.cast_one]
  rw [hc]
  have hM0 : (M : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have h2M : (2 * (M : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
  have hA : (1 : ℝ) - 1 / M = ((M : ℝ) - 1) / M := by field_simp
  have hB : (2 : ℝ) - 1 / M = (2 * (M : ℝ) - 1) / M := by field_simp
  rw [hA, hB, div_div_div_cancel_right₀ hM0, div_pow]
