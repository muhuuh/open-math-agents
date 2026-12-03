import OMAStatements.S_arxiv_2101_02199
import Mathlib

namespace OMA.P_arxiv_2101_02199

open MeasureTheory ProbabilityTheory

/-- Exchange the two copies of every site where `p` holds. -/
def sw {ι : Type*} (p : ι → Prop) [DecidablePred p] (k : ι ⊕ ι) : ι ⊕ ι :=
  Sum.elim (fun x => if p x then Sum.inr x else Sum.inl x)
    (fun x => if p x then Sum.inl x else Sum.inr x) k

theorem sw_inl {ι : Type*} (p : ι → Prop) [DecidablePred p] (x : ι) :
    sw p (Sum.inl x) = if p x then Sum.inr x else Sum.inl x := rfl

theorem sw_inr {ι : Type*} (p : ι → Prop) [DecidablePred p] (x : ι) :
    sw p (Sum.inr x) = if p x then Sum.inl x else Sum.inr x := rfl

theorem sw_injective {ι : Type*} (p : ι → Prop) [DecidablePred p] :
    Function.Injective (sw p) := by
  intro a b h
  rcases a with x | x <;> rcases b with y | y <;> by_cases hx : p x <;> by_cases hy : p y <;>
    simp_all [sw_inl, sw_inr]

/-- The joint law of an independent family is unchanged by an injective re-indexing that keeps
each coordinate law. -/
theorem law {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ι ⊕ ι → Ω → ℝ)
    (hZ : ∀ k, Measurable (Z k)) (hind : iIndepFun Z P)
    (g : ι ⊕ ι → ι ⊕ ι) (hg : Function.Injective g)
    (hmap : ∀ k, P.map (Z (g k)) = P.map (Z k)) :
    IdentDistrib (fun ω k => Z (g k) ω) (fun ω k => Z k ω) P P := by
  have h1 : iIndepFun (fun k => Z (g k)) P := hind.precomp hg
  refine ⟨(measurable_pi_lambda _ fun k => hZ (g k)).aemeasurable,
    (measurable_pi_lambda _ fun k => hZ k).aemeasurable, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun k => (hZ (g k)).aemeasurable)).1 h1,
    (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hZ k).aemeasurable)).1 hind]
  congr 1
  funext k
  exact hmap k

theorem sw_map {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ι ⊕ ι → Ω → ℝ)
    (hZ : ∀ x, P.map (Z (Sum.inr x)) = P.map (Z (Sum.inl x)))
    (p : ι → Prop) [DecidablePred p] (k : ι ⊕ ι) :
    P.map (Z (sw p k)) = P.map (Z k) := by
  rcases k with x | x <;> by_cases hx : p x <;> simp [sw_inl, sw_inr, hx, hZ]

/-- The value of `f` at the first copy after the exchange `sw p`. -/
def V {Ω ι : Type*} (Z : ι ⊕ ι → Ω → ℝ) (f : (ι → ℝ) → ℝ) (p : ι → Prop) [DecidablePred p]
    (ω : Ω) : ℝ :=
  f (fun y => Z (sw p (Sum.inl y)) ω)

/-- Elementary L2 step: from the exchange identity and the equal second moments. -/
theorem step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a b c d : Ω → ℝ)
    (ha : MemLp a 2 P) (hb : MemLp b 2 P) (hc : MemLp c 2 P) (hd : MemLp d 2 P)
    (h1 : ∫ ω, a ω * (c ω - d ω) ∂P = ∫ ω, b ω * (d ω - c ω) ∂P)
    (h2 : ∫ ω, (c ω - d ω) ^ 2 ∂P = ∫ ω, (a ω - b ω) ^ 2 ∂P) :
    ∫ ω, a ω * (c ω - d ω) ∂P ≤ 1 / 2 * ∫ ω, (a ω - b ω) ^ 2 ∂P := by
  have hcd : MemLp (c - d) 2 P := hc.sub hd
  have hab : MemLp (a - b) 2 P := ha.sub hb
  have i1 : Integrable (fun ω => a ω * (c ω - d ω)) P := ha.integrable_mul hcd
  have i2 : Integrable (fun ω => b ω * (d ω - c ω)) P := hb.integrable_mul (hd.sub hc)
  have i3 : Integrable (fun ω => (a ω - b ω) * (c ω - d ω)) P := hab.integrable_mul hcd
  have i4 : Integrable (fun ω => (a ω - b ω) ^ 2) P := hab.integrable_sq
  have i5 : Integrable (fun ω => (c ω - d ω) ^ 2) P := hcd.integrable_sq
  have e1 : ∫ ω, (a ω - b ω) * (c ω - d ω) ∂P =
      ∫ ω, a ω * (c ω - d ω) ∂P + ∫ ω, b ω * (d ω - c ω) ∂P := by
    rw [← integral_add i1 i2]
    congr 1
    funext ω
    ring
  have i6 : Integrable (fun ω => ((a ω - b ω) ^ 2 + (c ω - d ω) ^ 2) / 2) P :=
    (i4.add i5).div_const 2
  have e2 : ∫ ω, (a ω - b ω) * (c ω - d ω) ∂P ≤
      ∫ ω, ((a ω - b ω) ^ 2 + (c ω - d ω) ^ 2) / 2 ∂P := by
    apply integral_mono i3 i6
    intro ω
    nlinarith [sq_nonneg (a ω - b ω - (c ω - d ω))]
  have e3 : ∫ ω, ((a ω - b ω) ^ 2 + (c ω - d ω) ^ 2) / 2 ∂P =
      (∫ ω, (a ω - b ω) ^ 2 ∂P + ∫ ω, (c ω - d ω) ^ 2 ∂P) / 2 := by
    rw [integral_div, integral_add i4 i5]
  linarith

theorem core {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ι ⊕ ι → Ω → ℝ)
    (hZ : ∀ k, Measurable (Z k)) (hind : iIndepFun Z P)
    (hZm : ∀ x, P.map (Z (Sum.inr x)) = P.map (Z (Sum.inl x)))
    (f : (ι → ℝ) → ℝ) (hf : Measurable f)
    (hL2 : MemLp (fun ω => f (fun y => Z (Sum.inl y) ω)) 2 P) :
    variance (fun ω => f (fun y => Z (Sum.inl y) ω)) P ≤
      (1 / 2) * ∑ x, ∫ ω, (f (fun y => Z (Sum.inl y) ω) -
        f (fun y => Z (sw (· = x) (Sum.inl y)) ω)) ^ 2 ∂P := by
  have hm : ∀ g : ι → ι ⊕ ι, Measurable fun z : ι ⊕ ι → ℝ => f (fun y => z (g y)) :=
    fun g => hf.comp (measurable_pi_lambda _ fun y => measurable_pi_apply (g y))
  have hlaw : ∀ (p : ι → Prop) [DecidablePred p],
      IdentDistrib (fun ω k => Z (sw p k) ω) (fun ω k => Z k ω) P P :=
    fun p _ => law P Z hZ hind (sw p) (sw_injective p) (sw_map P Z hZm p)
  have hint : ∀ (p : ι → Prop) [DecidablePred p] (Φ : (ι ⊕ ι → ℝ) → ℝ), Measurable Φ →
      ∫ ω, Φ (fun k => Z (sw p k) ω) ∂P = ∫ ω, Φ (fun k => Z k ω) ∂P :=
    fun p _ Φ hΦ => ((hlaw p).comp hΦ).integral_eq
  have hmem : ∀ (p : ι → Prop) [DecidablePred p], MemLp (V Z f p) 2 P :=
    fun p _ => ((hlaw p).comp (hm Sum.inl)).memLp_iff.2 hL2
  obtain ⟨e⟩ : Nonempty (ι ≃ Fin (Fintype.card ι)) := ⟨Fintype.equivFin ι⟩
  -- the exchange rules
  have C1 : ∀ x y : ι, sw (· = x) (sw (fun y : ι => (e y : ℕ) < e x) (Sum.inl y)) =
      sw (fun y : ι => (e y : ℕ) < e x + 1) (Sum.inl y) := by
    intro x y
    by_cases hy : y = x
    · subst hy
      simp [sw_inl, sw_inr]
    · have hne : (e y : ℕ) ≠ e x := fun h => hy (e.injective (Fin.ext h))
      by_cases hlt : (e y : ℕ) < e x
      · have h2 : (e y : ℕ) < e x + 1 := by omega
        simp only [sw_inl, sw_inr, hy, hlt, h2, ↓reduceIte]
      · have h2 : ¬ (e y : ℕ) < e x + 1 := by omega
        simp only [sw_inl, sw_inr, hy, hlt, h2, ↓reduceIte]
  have C2 : ∀ x y : ι, sw (· = x) (sw (fun y : ι => (e y : ℕ) < e x + 1) (Sum.inl y)) =
      sw (fun y : ι => (e y : ℕ) < e x) (Sum.inl y) := by
    intro x y
    by_cases hy : y = x
    · subst hy
      simp [sw_inl, sw_inr]
    · have hne : (e y : ℕ) ≠ e x := fun h => hy (e.injective (Fin.ext h))
      by_cases hlt : (e y : ℕ) < e x
      · have h2 : (e y : ℕ) < e x + 1 := by omega
        simp only [sw_inl, sw_inr, hy, hlt, h2, ↓reduceIte]
      · have h2 : ¬ (e y : ℕ) < e x + 1 := by omega
        simp only [sw_inl, sw_inr, hy, hlt, h2, ↓reduceIte]
  have C3 : ∀ x y : ι, sw (fun y : ι => (e y : ℕ) < e x) (sw (· = x) (Sum.inl y)) =
      sw (fun y : ι => (e y : ℕ) < e x + 1) (Sum.inl y) := by
    intro x y
    by_cases hy : y = x
    · subst hy
      simp [sw_inl, sw_inr]
    · have hne : (e y : ℕ) ≠ e x := fun h => hy (e.injective (Fin.ext h))
      by_cases hlt : (e y : ℕ) < e x
      · have h2 : (e y : ℕ) < e x + 1 := by omega
        simp only [sw_inl, sw_inr, hy, hlt, h2, ↓reduceIte]
      · have h2 : ¬ (e y : ℕ) < e x + 1 := by omega
        simp only [sw_inl, sw_inr, hy, hlt, h2, ↓reduceIte]
  -- the exchange identity and the equal second moments
  have I1 : ∀ x : ι,
      ∫ ω, f (fun y => Z (Sum.inl y) ω) *
        (V Z f (fun y : ι => (e y : ℕ) < e x) ω - V Z f (fun y : ι => (e y : ℕ) < e x + 1) ω) ∂P =
      ∫ ω, V Z f (· = x) ω *
        (V Z f (fun y : ι => (e y : ℕ) < e x + 1) ω - V Z f (fun y : ι => (e y : ℕ) < e x) ω) ∂P := by
    intro x
    have h := hint (· = x) (fun z => f (fun y => z (Sum.inl y)) *
        (f (fun y => z (sw (fun y : ι => (e y : ℕ) < e x) (Sum.inl y))) -
         f (fun y => z (sw (fun y : ι => (e y : ℕ) < e x + 1) (Sum.inl y)))))
      ((hm Sum.inl).mul ((hm _).sub (hm _)))
    simp only [C1, C2] at h
    exact h.symm
  have I2 : ∀ x : ι,
      ∫ ω, (V Z f (fun y : ι => (e y : ℕ) < e x) ω -
        V Z f (fun y : ι => (e y : ℕ) < e x + 1) ω) ^ 2 ∂P =
      ∫ ω, (f (fun y => Z (Sum.inl y) ω) - V Z f (· = x) ω) ^ 2 ∂P := by
    intro x
    have h := hint (fun y : ι => (e y : ℕ) < e x)
      (fun z => (f (fun y => z (Sum.inl y)) - f (fun y => z (sw (· = x) (Sum.inl y)))) ^ 2)
      (((hm Sum.inl).sub (hm _)).pow_const 2)
    simp only [C3] at h
    exact h
  -- independence of the two copies and equal means
  have hY : MemLp (fun ω => f (fun y => Z (Sum.inr y) ω)) 2 P := by
    have hV : V Z f (fun _ : ι => True) = fun ω => f (fun y => Z (Sum.inr y) ω) := by
      funext ω
      simp [V, sw_inl]
    rw [← hV]
    exact hmem _
  have hEY : ∫ ω, f (fun y => Z (Sum.inr y) ω) ∂P = ∫ ω, f (fun y => Z (Sum.inl y) ω) ∂P := by
    have h := hint (fun _ : ι => True) (fun z => f (fun y => z (Sum.inl y))) (hm Sum.inl)
    simpa [sw_inl] using h
  have hindXY : IndepFun (fun ω => f (fun y => Z (Sum.inl y) ω))
      (fun ω => f (fun y => Z (Sum.inr y) ω)) P := by
    have hdis : Disjoint (Finset.univ.image (Sum.inl : ι → ι ⊕ ι))
        (Finset.univ.image (Sum.inr : ι → ι ⊕ ι)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact absurd hy (by simp)
    have h := hind.indepFun_finset _ _ hdis hZ
    have h2 := h.comp
      (φ := fun v => f (fun y => v ⟨Sum.inl y, by simp⟩))
      (ψ := fun v => f (fun y => v ⟨Sum.inr y, by simp⟩))
      (hf.comp (measurable_pi_lambda _ fun y => measurable_pi_apply _))
      (hf.comp (measurable_pi_lambda _ fun y => measurable_pi_apply _))
    exact h2
  have hvar : variance (fun ω => f (fun y => Z (Sum.inl y) ω)) P =
      ∫ ω, f (fun y => Z (Sum.inl y) ω) *
        (f (fun y => Z (Sum.inl y) ω) - f (fun y => Z (Sum.inr y) ω)) ∂P := by
    rw [variance_eq_sub hL2]
    have hXY := hindXY.integral_mul_eq_mul_integral hL2.aestronglyMeasurable
      hY.aestronglyMeasurable
    have e1 : ∫ ω, f (fun y => Z (Sum.inl y) ω) *
        (f (fun y => Z (Sum.inl y) ω) - f (fun y => Z (Sum.inr y) ω)) ∂P =
        ∫ ω, f (fun y => Z (Sum.inl y) ω) ^ 2 ∂P -
          ∫ ω, f (fun y => Z (Sum.inl y) ω) * f (fun y => Z (Sum.inr y) ω) ∂P := by
      have hi : Integrable (fun ω => f (fun y => Z (Sum.inl y) ω) *
          f (fun y => Z (Sum.inr y) ω)) P := hL2.integrable_mul hY
      rw [← integral_sub hL2.integrable_sq hi]
      congr 1
      funext ω
      ring
    rw [e1]
    have e2 : ∫ ω, f (fun y => Z (Sum.inl y) ω) * f (fun y => Z (Sum.inr y) ω) ∂P =
        (∫ ω, f (fun y => Z (Sum.inl y) ω) ∂P) * ∫ ω, f (fun y => Z (Sum.inr y) ω) ∂P := hXY
    rw [e2, hEY]
    simp only [Pi.pow_apply]
    ring
  -- telescoping over the sites in the order given by `e`
  have hF0 : ∀ ω, V Z f (fun y : ι => (e y : ℕ) < 0) ω = f (fun y => Z (Sum.inl y) ω) := by
    intro ω
    simp [V, sw_inl]
  have hFn : ∀ ω, V Z f (fun y : ι => (e y : ℕ) < Fintype.card ι) ω =
      f (fun y => Z (Sum.inr y) ω) := by
    intro ω
    simp [V, sw_inl]
  have htel : ∀ ω, f (fun y => Z (Sum.inl y) ω) - f (fun y => Z (Sum.inr y) ω) =
      ∑ j ∈ Finset.range (Fintype.card ι),
        (V Z f (fun y : ι => (e y : ℕ) < j) ω - V Z f (fun y : ι => (e y : ℕ) < j + 1) ω) := by
    intro ω
    have h := Finset.sum_range_sub' (fun j => V Z f (fun y : ι => (e y : ℕ) < j) ω)
      (Fintype.card ι)
    rw [h, hF0, hFn]
  have hsplit : (fun ω => f (fun y => Z (Sum.inl y) ω) *
        (f (fun y => Z (Sum.inl y) ω) - f (fun y => Z (Sum.inr y) ω))) =
      fun ω => ∑ j ∈ Finset.range (Fintype.card ι), f (fun y => Z (Sum.inl y) ω) *
        (V Z f (fun y : ι => (e y : ℕ) < j) ω - V Z f (fun y : ι => (e y : ℕ) < j + 1) ω) := by
    funext ω
    rw [htel, Finset.mul_sum]
  calc variance (fun ω => f (fun y => Z (Sum.inl y) ω)) P
      = ∫ ω, f (fun y => Z (Sum.inl y) ω) *
        (f (fun y => Z (Sum.inl y) ω) - f (fun y => Z (Sum.inr y) ω)) ∂P := hvar
    _ = ∑ j ∈ Finset.range (Fintype.card ι), ∫ ω, f (fun y => Z (Sum.inl y) ω) *
        (V Z f (fun y : ι => (e y : ℕ) < j) ω - V Z f (fun y : ι => (e y : ℕ) < j + 1) ω) ∂P := by
        rw [hsplit, integral_finsetSum _ (fun j _ => (show Integrable (fun ω =>
          f (fun y => Z (Sum.inl y) ω) * (V Z f (fun y : ι => (e y : ℕ) < j) ω -
            V Z f (fun y : ι => (e y : ℕ) < j + 1) ω)) P from
          hL2.integrable_mul ((hmem _).sub (hmem _))))]
    _ = ∑ x, ∫ ω, f (fun y => Z (Sum.inl y) ω) *
        (V Z f (fun y : ι => (e y : ℕ) < e x) ω -
          V Z f (fun y : ι => (e y : ℕ) < e x + 1) ω) ∂P := by
        rw [Finset.sum_range]
        exact (Equiv.sum_comp e (fun i : Fin (Fintype.card ι) => ∫ ω, f (fun y => Z (Sum.inl y) ω) *
          (V Z f (fun y : ι => (e y : ℕ) < (i : ℕ)) ω -
            V Z f (fun y : ι => (e y : ℕ) < (i : ℕ) + 1) ω) ∂P)).symm
    _ ≤ ∑ x, 1 / 2 * ∫ ω, (f (fun y => Z (Sum.inl y) ω) - V Z f (· = x) ω) ^ 2 ∂P := by
        apply Finset.sum_le_sum
        intro x _
        exact step P (fun ω => f (fun y => Z (Sum.inl y) ω)) (V Z f (· = x))
          (V Z f (fun y : ι => (e y : ℕ) < e x)) (V Z f (fun y : ι => (e y : ℕ) < e x + 1))
          hL2 (hmem _) (hmem _) (hmem _) (I1 x) (I2 x)
    _ = (1 / 2) * ∑ x, ∫ ω, (f (fun y => Z (Sum.inl y) ω) -
        f (fun y => Z (sw (· = x) (Sum.inl y)) ω)) ^ 2 ∂P := by
        rw [Finset.mul_sum]
        rfl

end OMA.P_arxiv_2101_02199

open OMA.P_arxiv_2101_02199 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_02199.main := by
  intro Ω ι _ _ _ P _ η η' f hη hη' hf hind hid hL2
  have hZ : ∀ k, Measurable
      ((fun k : ι ⊕ ι => Sum.elim (fun x ω => η ω x) (fun x ω => η' ω x) k) k) := by
    intro k
    rcases k with x | x
    · exact (measurable_pi_apply x).comp hη
    · exact (measurable_pi_apply x).comp hη'
  have hZm : ∀ x, P.map ((fun k : ι ⊕ ι => Sum.elim (fun x ω => η ω x) (fun x ω => η' ω x) k)
      (Sum.inr x)) = P.map ((fun k : ι ⊕ ι => Sum.elim (fun x ω => η ω x)
        (fun x ω => η' ω x) k) (Sum.inl x)) := by
    intro x
    exact (hid x).map_eq.symm
  have key := core P _ hZ hind hZm f hf hL2
  have hupd : ∀ x ω, Function.update (η ω) x (η' ω x) =
      fun y => (fun k : ι ⊕ ι => Sum.elim (fun x ω => η ω x) (fun x ω => η' ω x) k)
        (sw (· = x) (Sum.inl y)) ω := by
    intro x ω
    funext y
    by_cases hy : y = x
    · subst hy
      simp [sw_inl]
    · simp [Function.update_of_ne hy, sw_inl, hy]
  simp_rw [hupd]
  exact key
