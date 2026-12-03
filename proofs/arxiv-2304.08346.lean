import OMAStatements.S_arxiv_2304_08346
import Mathlib

namespace OMA.P_arxiv_2304_08346

open Finset

theorem sum_poly4 {n : ℕ} (k : Fin n → ℝ) (c0 c1 c2 c3 c4 : ℝ) :
    ∑ l, (c0 + c1 * k l + c2 * k l ^ 2 + c3 * k l ^ 3 + c4 * k l ^ 4) =
      n * c0 + c1 * ∑ l, k l + c2 * ∑ l, k l ^ 2 + c3 * ∑ l, k l ^ 3 + c4 * ∑ l, k l ^ 4 := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem row_sum {n : ℕ} (k : Fin n → ℝ) (hs : ∑ i, k i = 0) (a : ℝ) :
    ∑ l, (a - k l) ^ 2 = n * a ^ 2 + ∑ l, k l ^ 2 := by
  have h := sum_poly4 k (a ^ 2) (-2 * a) 1 0 0
  rw [hs] at h
  rw [Finset.sum_congr rfl (fun l _ => (show (a - k l) ^ 2 =
    a ^ 2 + (-2 * a) * k l + 1 * k l ^ 2 + 0 * k l ^ 3 + 0 * k l ^ 4 by ring)), h]
  ring

theorem col_sum {n : ℕ} (k : Fin n → ℝ) (hs : ∑ i, k i = 0) (a : ℝ) :
    ∑ j, (k j - a) ^ 2 = n * a ^ 2 + ∑ l, k l ^ 2 := by
  rw [← row_sum k hs a]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- Sum of squared differences over pairs of indices avoiding `i` and `l`. -/
noncomputable def avoid {n : ℕ} (k : Fin n → ℝ) (i l : Fin n) : ℝ :=
  ∑ j ∈ (univ.erase i).erase l, ∑ m ∈ (univ.erase i).erase l, (k j - k m) ^ 2

theorem avoid_nonneg {n : ℕ} (k : Fin n → ℝ) (i l : Fin n) : 0 ≤ avoid k i l :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem sum_avoid {n : ℕ} {i l : Fin n} (hil : i ≠ l) (g : Fin n → ℝ) :
    ∑ j ∈ (univ.erase i).erase l, g j = ∑ j, g j - g i - g l := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩),
    Finset.sum_erase_eq_sub (Finset.mem_univ i)]

theorem avoid_eq {n : ℕ} (k : Fin n → ℝ) (hs : ∑ i, k i = 0) {i l : Fin n} (hil : i ≠ l) :
    avoid k i l = 2 * n * (∑ j, k j ^ 2) - 2 * (n * k i ^ 2 + ∑ j, k j ^ 2)
      - 2 * (n * k l ^ 2 + ∑ j, k j ^ 2) + 2 * (k i - k l) ^ 2 := by
  unfold avoid
  rw [Finset.sum_congr rfl (fun j _ => sum_avoid hil (fun m => (k j - k m) ^ 2)), sum_avoid hil]
  simp only [Finset.sum_sub_distrib, row_sum k hs, col_sum k hs, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem main_ident {n : ℕ} (k : Fin n → ℝ) (hs : ∑ i, k i = 0) :
    ∑ i, ∑ l, (k i - k l) ^ 2 * avoid k i l =
      4 * (((n : ℝ) ^ 2 - 3 * n + 3) * (∑ j, k j ^ 2) ^ 2 - n * (n - 1) * ∑ j, k j ^ 4) := by
  have hpoly : ∀ c0 c1 c2 c3 c4 : ℝ,
      ∑ l, (c0 + c1 * k l + c2 * k l ^ 2 + c3 * k l ^ 3 + c4 * k l ^ 4) =
        n * c0 + c2 * (∑ j, k j ^ 2) + c3 * (∑ j, k j ^ 3) + c4 * (∑ j, k j ^ 4) := by
    intro c0 c1 c2 c3 c4
    rw [sum_poly4, hs]
    ring
  have step : ∀ i l, (k i - k l) ^ 2 * avoid k i l =
      ((2 * n * (∑ j, k j ^ 2) - 4 * (∑ j, k j ^ 2)) * k i ^ 2 + (2 - 2 * n) * k i ^ 4)
      + ((8 * (∑ j, k j ^ 2) - 4 * n * (∑ j, k j ^ 2)) * k i + (4 * n - 8) * k i ^ 3) * k l
      + ((12 - 4 * n) * k i ^ 2 + 2 * n * (∑ j, k j ^ 2) - 4 * (∑ j, k j ^ 2)) * k l ^ 2
      + ((4 * n - 8) * k i) * k l ^ 3 + (2 - 2 * n) * k l ^ 4 := by
    intro i l
    by_cases hil : i = l
    · subst hil
      ring
    · rw [avoid_eq k hs hil]
      ring
  revert hpoly step
  generalize ∑ j, k j ^ 2 = P
  generalize ∑ j, k j ^ 3 = Q
  generalize ∑ j, k j ^ 4 = R
  intro hpoly step
  calc ∑ i, ∑ l, (k i - k l) ^ 2 * avoid k i l
      = ∑ i, ∑ l, (((2 * n * P - 4 * P) * k i ^ 2 + (2 - 2 * n) * k i ^ 4)
          + ((8 * P - 4 * n * P) * k i + (4 * n - 8) * k i ^ 3) * k l
          + ((12 - 4 * n) * k i ^ 2 + 2 * n * P - 4 * P) * k l ^ 2
          + ((4 * n - 8) * k i) * k l ^ 3 + (2 - 2 * n) * k l ^ 4) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => step i l))
    _ = ∑ i, (n * ((2 * n * P - 4 * P) * k i ^ 2 + (2 - 2 * n) * k i ^ 4)
          + ((12 - 4 * n) * k i ^ 2 + 2 * n * P - 4 * P) * P
          + ((4 * n - 8) * k i) * Q + (2 - 2 * n) * R) :=
        Finset.sum_congr rfl (fun i _ => hpoly _ _ _ _ _)
    _ = ∑ i, (((2 * n * P - 4 * P) * P + (2 - 2 * n) * R) + ((4 * n - 8) * Q) * k i
          + (n * (2 * n * P - 4 * P) + (12 - 4 * n) * P) * k i ^ 2 + 0 * k i ^ 3
          + (n * (2 - 2 * n)) * k i ^ 4) :=
        Finset.sum_congr rfl (fun i _ => by ring)
    _ = n * ((2 * n * P - 4 * P) * P + (2 - 2 * n) * R)
          + (n * (2 * n * P - 4 * P) + (12 - 4 * n) * P) * P + 0 * Q
          + (n * (2 - 2 * n)) * R := hpoly _ _ _ _ _
    _ = 4 * (((n : ℝ) ^ 2 - 3 * n + 3) * P ^ 2 - n * (n - 1) * R) := by ring

theorem total_nonneg {n : ℕ} (k : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ l, (k i - k l) ^ 2 * avoid k i l :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ =>
    mul_nonneg (sq_nonneg _) (avoid_nonneg k i l)))

theorem pair_or {n : ℕ} (k : Fin n → ℝ) (h0 : ∑ i, ∑ l, (k i - k l) ^ 2 * avoid k i l = 0) :
    ∀ i l, k i ≠ k l → ∀ j m, j ≠ i → j ≠ l → m ≠ i → m ≠ l → k j = k m := by
  intro i l hkl j m hji hjl hmi hml
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun l _ =>
    mul_nonneg (sq_nonneg _) (avoid_nonneg k i l)))).mp h0 i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
    mul_nonneg (sq_nonneg _) (avoid_nonneg k i l))).mp h1 l (Finset.mem_univ _)
  have hw : (k i - k l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hkl)
  have ha : avoid k i l = 0 := (mul_eq_zero.mp h2).resolve_left hw
  unfold avoid at ha
  have hjE : j ∈ (univ.erase i).erase l :=
    Finset.mem_erase.mpr ⟨hjl, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩⟩
  have hmE : m ∈ (univ.erase i).erase l :=
    Finset.mem_erase.mpr ⟨hml, Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ _⟩⟩
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg
    (fun m _ => sq_nonneg (k j - k m)))).mp ha j hjE
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => sq_nonneg (k j - k m))).mp h3 m hmE
  have h5 : k j - k m = 0 := (pow_eq_zero_iff two_ne_zero).mp h4
  linarith

theorem exists_out {n : ℕ} (hn : 4 ≤ n) (a b c : Fin n) : ∃ j, j ≠ a ∧ j ≠ b ∧ j ≠ c := by
  by_contra h
  simp only [not_exists, not_and, ne_eq, not_not] at h
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b, c} := by
    intro j _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : j = a
    · exact Or.inl h1
    by_cases h2 : j = b
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (h j h1 h2))
  have h4 := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at h4
  have h5 := Finset.card_le_three (a := a) (b := b) (c := c)
  omega

theorem structure4 {n : ℕ} (hn : 4 ≤ n) (k : Fin n → ℝ)
    (H : ∀ i l, k i ≠ k l → ∀ j m, j ≠ i → j ≠ l → m ≠ i → m ≠ l → k j = k m) :
    ∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → k j = c := by
  by_cases hall : ∀ i l, k i = k l
  · exact ⟨⟨0, by omega⟩, k ⟨0, by omega⟩, fun j _ => hall j _⟩
  · simp only [not_forall] at hall
    obtain ⟨i, l, hil⟩ := hall
    obtain ⟨j0, hj0i, hj0l, -⟩ := exists_out hn i l i
    have hrest : ∀ j, j ≠ i → j ≠ l → k j = k j0 :=
      fun j hji hjl => H i l hil j j0 hji hjl hj0i hj0l
    by_cases hki : k i = k j0
    · refine ⟨l, k j0, fun j hjl => ?_⟩
      by_cases hji : j = i
      · rw [hji, hki]
      · exact hrest j hji hjl
    · refine ⟨i, k j0, fun j hji => ?_⟩
      by_cases hjl : j = l
      · rw [hjl]
        obtain ⟨j1, hj1i, hj1l, hj1j0⟩ := exists_out hn i l j0
        have hli : l ≠ i := fun h => hil (by rw [h])
        have hlj0 : l ≠ j0 := fun h => hj0l h.symm
        have e1 : k l = k j1 := H i j0 hki l j1 hli hlj0 hj1i hj1j0
        rw [e1]
        exact hrest j1 hj1i hj1l
      · exact hrest j hji hjl

theorem sum_one_out {n : ℕ} (hn : 1 ≤ n) (k : Fin n → ℝ) (i0 : Fin n) (c : ℝ)
    (hc : ∀ j, j ≠ i0 → k j = c) (p : ℕ) :
    ∑ j, k j ^ p = k i0 ^ p + ((n : ℝ) - 1) * c ^ p := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  congr 1
  rw [Finset.sum_congr rfl (fun j hj => show k j ^ p = c ^ p by
      rw [hc j (Finset.ne_of_mem_erase hj)]),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]

theorem case_big {n : ℕ} (hn4 : 4 ≤ n) (h3 : n ≠ 3) (k : Fin n → ℝ) (hs : ∑ i, k i = 0) :
    OMA.S_arxiv_2304_08346.invariant k ≤ 0 ∧ (OMA.S_arxiv_2304_08346.invariant k = 0 ↔
      ∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → k j = c) := by
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hden : (0 : ℝ) < n * (n - 1) := by nlinarith
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have key : OMA.S_arxiv_2304_08346.invariant k * (n * (n - 1)) =
      n * (n - 1) * (∑ j, k j ^ 4) - ((n : ℝ) ^ 2 - 3 * n + 3) * (∑ j, k j ^ 2) ^ 2 := by
    unfold OMA.S_arxiv_2304_08346.invariant
    rw [if_neg h3]
    field_simp
  have hW := main_ident k hs
  have hnn := total_nonneg k
  refine ⟨?_, ?_⟩
  · by_contra hc
    have := mul_pos (not_le.mp hc) hden
    linarith
  · constructor
    · intro h0
      rw [h0, zero_mul] at key
      have hz : ∑ i, ∑ l, (k i - k l) ^ 2 * avoid k i l = 0 := by linarith
      exact structure4 hn4 k (pair_or k hz)
    · rintro ⟨i0, c, hc⟩
      have e1 := sum_one_out (by omega) k i0 c hc 1
      simp only [pow_one] at e1
      rw [hs] at e1
      have e2 := sum_one_out (by omega) k i0 c hc 2
      have e4 := sum_one_out (by omega) k i0 c hc 4
      have hk : k i0 = -(((n : ℝ) - 1) * c) := by linarith
      rw [e2, e4, hk] at key
      have hzero : OMA.S_arxiv_2304_08346.invariant k * (n * (n - 1)) = 0 := by
        rw [key]
        ring
      exact (mul_eq_zero.mp hzero).resolve_right (ne_of_gt hden)

theorem case_three (k : Fin 3 → ℝ) :
    OMA.S_arxiv_2304_08346.invariant k ≤ 0 ∧ (OMA.S_arxiv_2304_08346.invariant k = 0 ↔
      ∃ i : Fin 3, ∃ c : ℝ, ∀ j : Fin 3, j ≠ i → k j = c) := by
  unfold OMA.S_arxiv_2304_08346.invariant
  rw [if_pos rfl]
  have nn : ∀ a b c : Fin 3, 0 ≤ (k a - k b) ^ 2 * (k b - k c) ^ 2 * (k c - k a) ^ 2 :=
    fun a b c => by positivity
  refine ⟨neg_nonpos.mpr (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => nn a b c), ?_⟩
  constructor
  · intro h
    rw [neg_eq_zero] at h
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
      Finset.sum_nonneg (fun c _ => nn a b c)))).mp h 0 (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      Finset.sum_nonneg (fun c _ => nn 0 b c))).mp h1 1 (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => nn 0 1 c)).mp h2 2
      (Finset.mem_univ _)
    rcases mul_eq_zero.mp h3 with h4 | h4
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · have e : k 0 = k 1 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h5)
        refine ⟨2, k 0, fun j hj => ?_⟩
        fin_cases j
        · rfl
        · exact e.symm
        · exact (hj rfl).elim
      · have e : k 1 = k 2 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h5)
        refine ⟨0, k 1, fun j hj => ?_⟩
        fin_cases j
        · exact (hj rfl).elim
        · rfl
        · exact e.symm
    · have e : k 2 = k 0 := sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h4)
      refine ⟨1, k 0, fun j hj => ?_⟩
      fin_cases j
      · rfl
      · exact (hj rfl).elim
      · exact e
  · rintro ⟨i0, c, hc⟩
    have e : ∀ a b : Fin 3, a ≠ i0 → b ≠ i0 → k a = k b :=
      fun a b ha hb => (hc a ha).trans (hc b hb).symm
    rw [neg_eq_zero]
    simp only [Fin.sum_univ_three]
    fin_cases i0
    · rw [e 2 1 (by decide) (by decide)]
      ring
    · rw [e 2 0 (by decide) (by decide)]
      ring
    · rw [e 1 0 (by decide) (by decide)]
      ring

end OMA.P_arxiv_2304_08346

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_08346.main := by
  intro n hn k hs
  by_cases h3 : n = 3
  · subst h3
    exact OMA.P_arxiv_2304_08346.case_three k
  · exact OMA.P_arxiv_2304_08346.case_big (by omega) h3 k hs
