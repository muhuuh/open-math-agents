import OMAStatements.S_mo_395670
import Mathlib

namespace OMA.P_mo_395670

open Polynomial

theorem no_sq_root (x : ℚ_[3]) : x ^ 2 + 3 ≠ 0 := by
  intro h
  have h1 : x ^ 2 = ((-3 : ℤ) : ℚ_[3]) := by
    push_cast
    linear_combination h
  have h2 := congrArg Padic.valuation h1
  rw [Padic.valuation_pow, Padic.valuation_intCast] at h2
  have h3 : padicValInt 3 (-3) = 1 := by
    rw [padicValInt, show ((-3 : ℤ)).natAbs = 3 from rfl]
    exact padicValNat_self
  rw [h3] at h2
  push_cast at h2
  omega

theorem no_cube_root (x : ℚ_[3]) : x ^ 3 - 3 ≠ 0 := by
  intro h
  have h1 : x ^ 3 = ((3 : ℤ) : ℚ_[3]) := by
    push_cast
    linear_combination h
  have h2 := congrArg Padic.valuation h1
  rw [Padic.valuation_pow, Padic.valuation_intCast] at h2
  have h3 : padicValInt 3 3 = 1 := by
    rw [padicValInt, show ((3 : ℤ)).natAbs = 3 from rfl]
    exact padicValNat_self
  rw [h3] at h2
  push_cast at h2
  omega

theorem irr2 : Irreducible (X ^ 2 + C (3 : ℚ_[3])) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_add_C]
    exact Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩
  · intro x hx
    rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at hx
    exact no_sq_root x hx

theorem irr3 : Irreducible (X ^ 3 - C (3 : ℚ_[3])) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_sub_C]
    exact Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩
  · intro x hx
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hx
    exact no_cube_root x hx

theorem inf_bot (A E : IntermediateField ℚ_[3] (AlgebraicClosure ℚ_[3]))
    (hA : Module.finrank ℚ_[3] A = 3) (hE : Module.finrank ℚ_[3] E = 2) : A ⊓ E = ⊥ := by
  have hd1 := IntermediateField.finrank_dvd_of_le_right (inf_le_left : A ⊓ E ≤ A)
  have hd2 := IntermediateField.finrank_dvd_of_le_right (inf_le_right : A ⊓ E ≤ E)
  rw [hA] at hd1
  rw [hE] at hd2
  have h := Nat.dvd_gcd hd1 hd2
  have hg : Nat.gcd 3 2 = 1 := by norm_num
  rw [hg, Nat.dvd_one] at h
  exact IntermediateField.finrank_eq_one_iff.1 h

theorem finrank_of_root (x : AlgebraicClosure ℚ_[3]) (p : ℚ_[3][X]) (hirr : Irreducible p)
    (hmon : p.Monic) (hx : aeval x p = 0) :
    IsIntegral ℚ_[3] x ∧
      Module.finrank ℚ_[3] (IntermediateField.adjoin ℚ_[3] {x}) = p.natDegree := by
  have hi : IsIntegral ℚ_[3] x := ⟨p, hmon, by rw [← aeval_def]; exact hx⟩
  refine ⟨hi, ?_⟩
  rw [IntermediateField.adjoin.finrank hi, ← minpoly.eq_of_irreducible_of_monic hirr hx hmon]

end OMA.P_mo_395670

open OMA.P_mo_395670 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_395670.main := by
  have hinj := (algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3])).injective
  have hmon2 : (X ^ 2 + C (3 : ℚ_[3])).Monic := monic_X_pow_add_C (3 : ℚ_[3]) (by norm_num)
  have hmon3 : (X ^ 3 - C (3 : ℚ_[3])).Monic := monic_X_pow_sub_C (3 : ℚ_[3]) (by norm_num)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective (AlgebraicClosure ℚ_[3]) hinj
    (X ^ 2 + C (3 : ℚ_[3])) (degree_pos_of_irreducible irr2).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective (AlgebraicClosure ℚ_[3]) hinj
    (X ^ 3 - C (3 : ℚ_[3])) (degree_pos_of_irreducible irr3).ne'
  have hβ2 : β ^ 2 = -3 := by
    have h := hβ
    simp only [map_add, map_pow, aeval_X, map_ofNat] at h
    linear_combination h
  have hα3 : α ^ 3 = 3 := by
    have h := hα
    simp only [map_sub, map_pow, aeval_X, map_ofNat] at h
    linear_combination h
  have hne : ∀ n : ℕ, (n : ℚ_[3]) ≠ 0 → ((n : AlgebraicClosure ℚ_[3])) ≠ 0 := by
    intro n hn h
    apply hn
    apply hinj
    rw [map_natCast, map_zero]
    exact h
  have h2ne : (2 : AlgebraicClosure ℚ_[3]) ≠ 0 := by
    have := hne 2 (by norm_num)
    exact_mod_cast this
  have h3ne : (3 : AlgebraicClosure ℚ_[3]) ≠ 0 := by
    have := hne 3 (by norm_num)
    exact_mod_cast this
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply h3ne
    rw [← hα3]
    ring
  set γ : AlgebraicClosure ℚ_[3] := α * (β - 1) * 2⁻¹ with hγ
  have hinv2 : (2 : AlgebraicClosure ℚ_[3]) * 2⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have hinvα : α * α⁻¹ = 1 := mul_inv_cancel₀ hα0
  have h2γ : γ + γ = α * (β - 1) := by
    rw [hγ]
    linear_combination (α * (β - 1)) * hinv2
  have hγ3 : γ ^ 3 = 3 := by
    have h8 : (2 : AlgebraicClosure ℚ_[3]) ^ 3 * γ ^ 3 = 2 ^ 3 * 3 := by
      have : (2 : AlgebraicClosure ℚ_[3]) * γ = α * (β - 1) := by linear_combination h2γ
      rw [← mul_pow, this, mul_pow]
      linear_combination (β - 1) ^ 3 * hα3 + 3 * (β - 3) * hβ2
    exact mul_left_cancel₀ (pow_ne_zero 3 h2ne) h8
  have hγ' : aeval γ (X ^ 3 - C (3 : ℚ_[3])) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_ofNat]
    rw [hγ3, sub_self]
  obtain ⟨hβi, hfβ⟩ := finrank_of_root β _ irr2 hmon2 hβ
  obtain ⟨hαi, hfα⟩ := finrank_of_root α _ irr3 hmon3 hα
  obtain ⟨hγi, hfγ⟩ := finrank_of_root γ _ irr3 hmon3 hγ'
  rw [natDegree_X_pow_add_C] at hfβ
  rw [natDegree_X_pow_sub_C] at hfα hfγ
  refine ⟨IntermediateField.adjoin ℚ_[3] {β}, IntermediateField.adjoin ℚ_[3] {α},
    IntermediateField.adjoin ℚ_[3] {γ}, hfβ, IntermediateField.adjoin.finiteDimensional hαi,
    IntermediateField.adjoin.finiteDimensional hγi, inf_bot _ _ hfα hfβ, inf_bot _ _ hfγ hfβ,
    ?_, by rw [hfα]; norm_num, by rw [hfγ]; norm_num⟩
  rw [IntermediateField.adjoin_simple_le_iff]
  have ha : α ∈ IntermediateField.adjoin ℚ_[3] {α} ⊔ IntermediateField.adjoin ℚ_[3] {γ} :=
    le_sup_left (a := IntermediateField.adjoin ℚ_[3] {α})
      (IntermediateField.mem_adjoin_simple_self ℚ_[3] α)
  have hg : γ ∈ IntermediateField.adjoin ℚ_[3] {α} ⊔ IntermediateField.adjoin ℚ_[3] {γ} :=
    le_sup_right (a := IntermediateField.adjoin ℚ_[3] {α})
      (IntermediateField.mem_adjoin_simple_self ℚ_[3] γ)
  have hβeq : β = (γ + γ) * α⁻¹ + 1 := by
    linear_combination (-(β - 1)) * hinvα + (-α⁻¹) * h2γ
  rw [hβeq]
  exact add_mem (mul_mem (add_mem hg hg) (inv_mem ha)) (one_mem _)
