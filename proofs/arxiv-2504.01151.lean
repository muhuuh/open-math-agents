import OMAStatements.S_arxiv_2504_01151
import Mathlib

namespace OMA.P_arxiv_2504_01151

open OMA.S_arxiv_2504_01151 unitInterval

/-- Spherical coordinates on the unit square: the first variable is the polar angle
(scaled by pi), the second one the azimuth (scaled to run over [-pi, pi]). -/
noncomputable def qv (p : I × I) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (![Real.cos (Real.pi * (p.1 : ℝ)),
    Real.sin (Real.pi * (p.1 : ℝ)) * Real.cos (Real.pi * (2 * (p.2 : ℝ) - 1)),
    Real.sin (Real.pi * (p.1 : ℝ)) * Real.sin (Real.pi * (2 * (p.2 : ℝ) - 1))] : Fin 3 → ℝ)

theorem qv0 (p : I × I) : qv p 0 = Real.cos (Real.pi * (p.1 : ℝ)) := rfl

theorem qv1 (p : I × I) :
    qv p 1 = Real.sin (Real.pi * (p.1 : ℝ)) * Real.cos (Real.pi * (2 * (p.2 : ℝ) - 1)) := rfl

theorem qv2 (p : I × I) :
    qv p 2 = Real.sin (Real.pi * (p.1 : ℝ)) * Real.sin (Real.pi * (2 * (p.2 : ℝ) - 1)) := rfl

theorem qv_ext (p : I × I) (v : EuclideanSpace ℝ (Fin 3))
    (h0 : Real.cos (Real.pi * (p.1 : ℝ)) = v 0)
    (h1 : Real.sin (Real.pi * (p.1 : ℝ)) * Real.cos (Real.pi * (2 * (p.2 : ℝ) - 1)) = v 1)
    (h2 : Real.sin (Real.pi * (p.1 : ℝ)) * Real.sin (Real.pi * (2 * (p.2 : ℝ) - 1)) = v 2) :
    qv p = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem qv_norm (p : I × I) : ‖qv p‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, qv0, qv1, qv2]
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * (p.1 : ℝ))
  have h2 := Real.sin_sq_add_cos_sq (Real.pi * (2 * (p.2 : ℝ) - 1))
  have h : Real.cos (Real.pi * (p.1 : ℝ)) ^ 2
      + (Real.sin (Real.pi * (p.1 : ℝ)) * Real.cos (Real.pi * (2 * (p.2 : ℝ) - 1))) ^ 2
      + (Real.sin (Real.pi * (p.1 : ℝ)) * Real.sin (Real.pi * (2 * (p.2 : ℝ) - 1))) ^ 2 = 1 := by
    linear_combination h1 + (Real.sin (Real.pi * (p.1 : ℝ))) ^ 2 * h2
  rw [h, Real.sqrt_one]

theorem qv_cont : Continuous qv := by
  unfold qv
  refine (PiLp.continuous_toLp _ _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- The parametrization of the sphere by the unit square. -/
noncomputable def q (p : I × I) : S2 := ⟨qv p, mem_sphere_zero_iff_norm.2 (qv_norm p)⟩

theorem q_val (p : I × I) : (q p : EuclideanSpace ℝ (Fin 3)) = qv p := rfl

theorem q_cont : Continuous q := qv_cont.subtype_mk _

theorem q_zero (s : I) : q (0, s) = q (0, 0) := by
  apply Subtype.ext
  simp only [q_val]
  apply qv_ext <;> simp [qv0, qv1, qv2]

theorem q_one (s : I) : q (1, s) = q (1, 0) := by
  apply Subtype.ext
  simp only [q_val]
  apply qv_ext <;> simp [qv0, qv1, qv2]

theorem q_edge (t : I) : q (t, 0) = q (t, 1) := by
  apply Subtype.ext
  simp only [q_val]
  apply qv_ext <;> norm_num [qv0, qv1, qv2]

theorem mem_Icc_pi (t : I) : Real.pi * (t : ℝ) ∈ Set.Icc 0 Real.pi :=
  ⟨mul_nonneg Real.pi_pos.le t.2.1, mul_le_of_le_one_right Real.pi_pos.le t.2.2⟩

theorem q_fiber (a b : I × I) (hab : q a = q b) :
    a = b ∨ ((a.1 : ℝ) = 0 ∧ (b.1 : ℝ) = 0) ∨ ((a.1 : ℝ) = 1 ∧ (b.1 : ℝ) = 1) ∨
      (a.1 = b.1 ∧ (((a.2 : ℝ) = 0 ∧ (b.2 : ℝ) = 1) ∨ ((a.2 : ℝ) = 1 ∧ (b.2 : ℝ) = 0))) := by
  obtain ⟨t, s⟩ := a
  obtain ⟨t', s'⟩ := b
  have h0 := congrArg (fun x : S2 => (x : EuclideanSpace ℝ (Fin 3)) 0) hab
  have h1 := congrArg (fun x : S2 => (x : EuclideanSpace ℝ (Fin 3)) 1) hab
  have h2 := congrArg (fun x : S2 => (x : EuclideanSpace ℝ (Fin 3)) 2) hab
  simp only [q_val, qv0, qv1, qv2] at h0 h1 h2
  have htt : Real.pi * (t : ℝ) = Real.pi * (t' : ℝ) :=
    Real.injOn_cos (mem_Icc_pi t) (mem_Icc_pi t') h0
  have ht : (t : ℝ) = t' := mul_left_cancel₀ Real.pi_ne_zero htt
  have ht' : t = t' := Subtype.ext ht
  rcases eq_or_lt_of_le t.2.1 with h | h
  · right; left
    exact ⟨h.symm, by rw [← ht]; exact h.symm⟩
  rcases eq_or_lt_of_le t.2.2 with h' | h'
  · right; right; left
    exact ⟨h', by rw [← ht]; exact h'⟩
  have hsin : 0 < Real.sin (Real.pi * (t : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos Real.pi_pos h
    · have := mul_lt_mul_of_pos_left h' Real.pi_pos
      linarith
  rw [← htt] at h1 h2
  have hc := mul_left_cancel₀ hsin.ne' h1
  have hs := mul_left_cancel₀ hsin.ne' h2
  have hexp : Circle.exp (Real.pi * (2 * (s : ℝ) - 1)) =
      Circle.exp (Real.pi * (2 * (s' : ℝ) - 1)) := by
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_exp]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, hc]
    · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, hs]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
  have hm' : Real.pi * (2 * ((s : ℝ) - s' - m)) = 0 := by linear_combination hm
  have hsm : (s : ℝ) = s' + m := by
    rcases mul_eq_zero.1 hm' with h3 | h3
    · exact absurd h3 Real.pi_ne_zero
    · linarith
  have hm1 : (m : ℝ) ≤ 1 := by linarith [s.2.2, s'.2.1]
  have hm2 : (-1 : ℝ) ≤ m := by linarith [s.2.1, s'.2.2]
  have hm1' : m ≤ 1 := by exact_mod_cast hm1
  have hm2' : -1 ≤ m := by exact_mod_cast hm2
  rcases (by omega : m = -1 ∨ m = 0 ∨ m = 1) with rfl | rfl | rfl
  · right; right; right
    refine ⟨ht', Or.inl ⟨?_, ?_⟩⟩
    · push_cast at hsm; linarith [s.2.1, s'.2.2]
    · push_cast at hsm; linarith [s.2.1, s'.2.2]
  · left
    push_cast at hsm
    rw [ht', Subtype.ext (show (s : ℝ) = s' by linarith)]
  · right; right; right
    refine ⟨ht', Or.inr ⟨?_, ?_⟩⟩
    · push_cast at hsm; linarith [s.2.2, s'.2.1]
    · push_cast at hsm; linarith [s.2.2, s'.2.1]

theorem q_surj : Function.Surjective q := by
  rintro ⟨v, hv⟩
  have hx : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
  have hn : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq v
    rw [hx, Fin.sum_univ_three] at this
    linarith
  have ha1 : -1 ≤ v 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  have ha2 : v 0 ≤ 1 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨v 1, v 2⟩ := ⟨_, rfl⟩
  have hre : z.re = v 1 := by rw [hz]
  have him : z.im = v 2 := by rw [hz]
  have hpi := Real.pi_pos
  refine ⟨(⟨Real.arccos (v 0) / Real.pi, ?_, ?_⟩,
    ⟨(Complex.arg z / Real.pi + 1) / 2, ?_, ?_⟩), ?_⟩
  · exact div_nonneg (Real.arccos_nonneg _) hpi.le
  · exact (div_le_one hpi).2 (Real.arccos_le_pi _)
  · have h := Complex.neg_pi_lt_arg z
    have : -1 < Complex.arg z / Real.pi := by
      rw [lt_div_iff₀ hpi]; linarith
    linarith
  · have h := Complex.arg_le_pi z
    have : Complex.arg z / Real.pi ≤ 1 := (div_le_one hpi).2 h
    linarith
  apply Subtype.ext
  rw [q_val]
  show qv _ = v
  have e1 : Real.pi * (Real.arccos (v 0) / Real.pi) = Real.arccos (v 0) := by
    field_simp
  have e2 : Real.pi * (2 * ((Complex.arg z / Real.pi + 1) / 2) - 1) = Complex.arg z := by
    rw [show 2 * ((Complex.arg z / Real.pi + 1) / 2) - 1 = Complex.arg z / Real.pi by ring]
    field_simp
  have hsin : Real.sin (Real.arccos (v 0)) = ‖z‖ := by
    rw [Real.sin_arccos, Complex.norm_eq_sqrt_sq_add_sq, hre, him]
    congr 1
    linarith
  apply qv_ext
  · simp only
    rw [e1, Real.cos_arccos ha1 ha2]
  · simp only
    rw [e1, e2, hsin, Complex.norm_mul_cos_arg, hre]
  · simp only
    rw [e1, e2, hsin, Complex.norm_mul_sin_arg, him]

end OMA.P_arxiv_2504_01151

open OMA.P_arxiv_2504_01151 OMA.S_arxiv_2504_01151 unitInterval in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_01151.main := by
  intro f
  have cov := Circle.isCoveringMap_exp
  let H : C(I × I, Circle) := f.comp ⟨q, q_cont⟩
  have hHq : ∀ p, H p = f (q p) := fun p => rfl
  let e0 : ℝ := Complex.arg (f (q (0, 0)) : ℂ)
  have hH0 : ∀ s, H (0, s) = Circle.exp ((ContinuousMap.const I e0) s) := by
    intro s
    rw [hHq, q_zero s, ContinuousMap.const_apply]
    exact (Circle.exp_arg (f (q (0, 0)))).symm
  let G : C(I × I, ℝ) := cov.liftHomotopy H (ContinuousMap.const I e0) hH0
  have hGl : ∀ p, Circle.exp (G p) = f (q p) := fun p =>
    (congrFun (cov.liftHomotopy_lifts H (ContinuousMap.const I e0) hH0) p).trans (hHq p)
  have hG0 : ∀ s, G (0, s) = e0 := fun s =>
    cov.liftHomotopy_zero H (ContinuousMap.const I e0) hH0 s
  have hG1 : ∀ s, G (1, s) = G (1, 0) := by
    intro s
    exact cov.const_of_comp (g := fun s => G (1, s))
      (G.continuous.comp (Continuous.prodMk_right (1 : I)))
      (fun a a' => by simp only [hGl, q_one a, q_one a']) s 0
  have hGe : ∀ t, G (t, 0) = G (t, 1) := by
    intro t
    have := cov.eq_of_comp_eq (g₁ := fun t => G (t, 0)) (g₂ := fun t => G (t, 1))
      (G.continuous.comp (Continuous.prodMk_left (0 : I)))
      (G.continuous.comp (Continuous.prodMk_left (1 : I)))
      (by funext t; simp only [Function.comp_apply, hGl, q_edge t]) 0
      (by simp only [hG0])
    exact congrFun this t
  have hdesc : ∀ a b, q a = q b → G a = G b := by
    intro a b hab
    obtain ⟨t, s⟩ := a
    obtain ⟨t', s'⟩ := b
    rcases q_fiber _ _ hab with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, (⟨h2, h3⟩ | ⟨h2, h3⟩)⟩
    · rw [h]
    · have e1 : t = 0 := Subtype.ext h1
      have e2 : t' = 0 := Subtype.ext h2
      rw [e1, e2, hG0, hG0]
    · have e1 : t = 1 := Subtype.ext h1
      have e2 : t' = 1 := Subtype.ext h2
      rw [e1, e2, hG1 s, hG1 s']
    · have e2 : s = 0 := Subtype.ext h2
      have e3 : s' = 1 := Subtype.ext h3
      simp only at h1 e2 e3
      rw [h1, e2, e3, hGe]
    · have e2 : s = 1 := Subtype.ext h2
      have e3 : s' = 0 := Subtype.ext h3
      simp only at h1 e2 e3
      rw [h1, e2, e3, hGe]
  have hquot := Topology.IsQuotientMap.of_surjective_continuous q_surj q_cont
  let phase : S2 → ℝ := fun x => G (Classical.choose (q_surj x)) / (2 * Real.pi)
  have hcomp : phase ∘ q = fun p => G p / (2 * Real.pi) := by
    funext p
    simp only [Function.comp_apply, phase]
    rw [hdesc _ _ (Classical.choose_spec (q_surj (q p)))]
  have hcont : Continuous phase := by
    rw [hquot.continuous_iff, hcomp]
    exact G.continuous.div_const _
  refine ⟨⟨phase, hcont⟩, fun x => ?_⟩
  simp only [ContinuousMap.coe_mk, phase]
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  rw [show 2 * Real.pi * (G (Classical.choose (q_surj x)) / (2 * Real.pi)) =
    G (Classical.choose (q_surj x)) by field_simp, hGl, Classical.choose_spec (q_surj x)]
