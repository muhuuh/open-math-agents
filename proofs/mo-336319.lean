import OMAStatements.S_mo_336319
import Mathlib

namespace OMA.P_mo_336319

open OMA.S_mo_336319 LieAlgebra.SpecialLinear

/-- The diagonal element h = diag(1, -1) of sl_2(C). -/
noncomputable def hh : L := singleSubSingle (0 : Fin 2) 1 (1 : ℂ)

theorem e_val : (e : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.single 0 1 1 := rfl

theorem hh_val : (hh : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.single 0 0 1 - Matrix.single 1 1 1 :=
  rfl

theorem hh_e : ⁅hh, e⁆ = (2 : ℂ) • e := by
  apply Subtype.ext
  show hh.val * e.val - e.val * hh.val = (2 : ℂ) • e.val
  rw [hh_val, e_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.single_apply] <;> norm_num

theorem entry_eq {M N : L} (h : M = N) (i j : Fin 2) :
    (M : Matrix (Fin 2) (Fin 2) ℂ) i j = (N : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  rw [h]

theorem e_ne : e ≠ 0 := by
  intro he
  have := entry_eq he 0 1
  simp [e_val] at this

theorem cent (y : L) : ⁅e, y⁆ = 0 ↔ ∃ a : ℂ, y = a • e := by
  constructor
  · intro hy
    have tr : (y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (y : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
      have := LinearMap.mem_ker.mp y.2
      rw [← Matrix.trace_fin_two]
      exact this
    have k00 : (y : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      have := entry_eq hy 0 0
      rw [sl_bracket] at this
      simpa [e_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] using this
    have k01 : (y : Matrix (Fin 2) (Fin 2) ℂ) 1 1 - (y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
      have := entry_eq hy 0 1
      rw [sl_bracket] at this
      simpa [e_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] using this
    have a00 : (y : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by linear_combination (tr - k01) / 2
    have a11 : (y : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by linear_combination (tr + k01) / 2
    refine ⟨(y : Matrix (Fin 2) (Fin 2) ℂ) 0 1, ?_⟩
    apply Subtype.ext
    show y.val = (y.val 0 1) • e.val
    rw [e_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a00, a11, k00]
  · rintro ⟨a, rfl⟩
    rw [lie_smul, lie_self, smul_zero]

theorem pow_rel {R : Type*} [Ring R] [Algebra ℂ R] (H A : R)
    (hHA : H * A - A * H = (2 : ℂ) • A) (k : ℕ) :
    H * A ^ k - A ^ k * H = (2 * (k : ℂ)) • A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : H * A = A * H + (2 : ℂ) • A := by rw [← hHA]; abel
    have e2 : H * A ^ k = A ^ k * H + (2 * (k : ℂ)) • A ^ k := by rw [← ih]; abel
    rw [pow_succ']
    calc H * (A * A ^ k) - A * A ^ k * H
        = (H * A) * A ^ k - A * A ^ k * H := by rw [mul_assoc H A]
      _ = A * (H * A ^ k) + (2 : ℂ) • (A * A ^ k) - A * A ^ k * H := by
          rw [e1, add_mul, smul_mul_assoc, mul_assoc A H]
      _ = A * (A ^ k * H) + (2 * (k : ℂ)) • (A * A ^ k) + (2 : ℂ) • (A * A ^ k)
            - A * A ^ k * H := by
          rw [e2, mul_add, mul_smul_comm]
      _ = (2 * ((k + 1 : ℕ) : ℂ)) • (A * A ^ k) := by
          rw [← mul_assoc A (A ^ k) H]
          push_cast
          module

theorem key {V : Type*} [AddCommGroup V] [Module ℂ V] (H A X : Module.End ℂ V)
    (hHA : H * A - A * H = (2 : ℂ) • A) (hHX : H * X - X * H = (2 : ℂ) • X)
    (hX : X ∈ Algebra.adjoin ℂ {A}) : ∃ c : ℂ, X = c • A := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hX
  obtain ⟨p, hp0⟩ := hX
  have hp : Polynomial.aeval A p = X := hp0
  let D : Module.End ℂ (Module.End ℂ V) := LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H
  have hD : ∀ T, D T = H * T - T * H := fun T => rfl
  have hind := Module.End.eigenspaces_iSupIndep D
  rw [iSupIndep_def] at hind
  have hdis := hind (2 : ℂ)
  have hn : p.natDegree < p.natDegree + 2 := by omega
  have hp' := hp
  rw [Polynomial.aeval_eq_sum_range' hn] at hp'
  have h1n : 1 ∈ Finset.range (p.natDegree + 2) := by simp
  rw [← Finset.add_sum_erase _ _ h1n] at hp'
  have hT1 : (∑ i ∈ (Finset.range (p.natDegree + 2)).erase 1, p.coeff i • A ^ i) ∈
      ⨆ (j : ℂ) (_ : j ≠ 2), D.eigenspace j := by
    apply Submodule.sum_mem
    intro i hi
    have hi1 : i ≠ 1 := Finset.ne_of_mem_erase hi
    have hne : 2 * (i : ℂ) ≠ 2 := by
      intro hc
      apply hi1
      have : (i : ℂ) = 1 := by linear_combination hc / 2
      exact_mod_cast this
    apply Submodule.mem_iSup_of_mem (2 * (i : ℂ))
    apply Submodule.mem_iSup_of_mem hne
    rw [Module.End.mem_eigenspace_iff, map_smul, hD, pow_rel H A hHA i, smul_comm]
  have hT2 : (∑ i ∈ (Finset.range (p.natDegree + 2)).erase 1, p.coeff i • A ^ i) ∈
      D.eigenspace 2 := by
    have : (∑ i ∈ (Finset.range (p.natDegree + 2)).erase 1, p.coeff i • A ^ i) =
        X - p.coeff 1 • A := by
      rw [← hp', pow_one]; abel
    rw [this, Module.End.mem_eigenspace_iff, map_sub, map_smul, hD, hD, hHX, hHA]
    module
  have hT0 := (Submodule.disjoint_def.mp hdis) _ hT2 hT1
  refine ⟨p.coeff 1, ?_⟩
  rw [← hp', hT0, pow_one, add_zero]

end OMA.P_mo_336319

open OMA.S_mo_336319 OMA.P_mo_336319 in
theorem OMA.solution : type_of% @OMA.S_mo_336319.main := by
  refine ⟨fun y => ?_, ?_⟩
  · rw [LieAlgebra.Prod.bracket_apply]
    constructor
    · intro hy
      have h1 : ⁅e, y.1⁆ = 0 := congrArg Prod.fst hy
      have h2 : ⁅e, y.2⁆ = 0 := congrArg Prod.snd hy
      obtain ⟨a, ha⟩ := (cent y.1).mp h1
      obtain ⟨b, hb⟩ := (cent y.2).mp h2
      exact ⟨a, b, Prod.ext ha hb⟩
    · rintro ⟨a, b, rfl⟩
      have h1 : ⁅e, a • e⁆ = 0 := (cent _).mpr ⟨a, rfl⟩
      have h2 : ⁅e, b • e⁆ = 0 := (cent _).mpr ⟨b, rfl⟩
      simp only [h1, h2]
      rfl
  · intro V _ _ _ _ hinj hX
    have hcomm : ∀ a b : L × L, LieModule.toEnd ℂ (L × L) V a * LieModule.toEnd ℂ (L × L) V b -
        LieModule.toEnd ℂ (L × L) V b * LieModule.toEnd ℂ (L × L) V a =
        LieModule.toEnd ℂ (L × L) V ⁅a, b⁆ := by
      intro a b
      ext m
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LieModule.toEnd_apply_apply, lie_lie]
    have hHA : LieModule.toEnd ℂ (L × L) V (hh, hh) * LieModule.toEnd ℂ (L × L) V (e, e) -
        LieModule.toEnd ℂ (L × L) V (e, e) * LieModule.toEnd ℂ (L × L) V (hh, hh) =
        (2 : ℂ) • LieModule.toEnd ℂ (L × L) V (e, e) := by
      rw [hcomm]
      simp only [LieAlgebra.Prod.bracket_apply, hh_e]
      rw [← map_smul, Prod.smul_mk]
    have hHX : LieModule.toEnd ℂ (L × L) V (hh, hh) * LieModule.toEnd ℂ (L × L) V (e, 0) -
        LieModule.toEnd ℂ (L × L) V (e, 0) * LieModule.toEnd ℂ (L × L) V (hh, hh) =
        (2 : ℂ) • LieModule.toEnd ℂ (L × L) V (e, 0) := by
      rw [hcomm]
      simp only [LieAlgebra.Prod.bracket_apply, hh_e, lie_zero]
      rw [← map_smul, Prod.smul_mk, smul_zero]
    obtain ⟨c, hc⟩ := key _ _ _ hHA hHX hX
    have hcc : ((e, 0) : L × L) = c • (e, e) := hinj (by rw [map_smul]; exact hc)
    have h1 := congrArg Prod.fst hcc
    have h2 := congrArg Prod.snd hcc
    simp only [Prod.smul_mk] at h1 h2
    exact e_ne (h1.trans h2.symm)
