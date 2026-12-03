import OMAStatements.S_arxiv_2610_05838
import Mathlib

namespace OMA.P_arxiv_2610_05838

open Set

/-- Coordinate form of a closed axis-parallel segment. -/
abbrev S (a b p : ℝ × ℝ) : Prop :=
  p.1 ∈ Icc (min a.1 b.1) (max a.1 b.1) ∧ p.2 ∈ Icc (min a.2 b.2) (max a.2 b.2)

/-- Coordinate form of an open axis-parallel segment. -/
abbrev O (a b p : ℝ × ℝ) : Prop :=
  p.1 ∈ openSegment ℝ a.1 b.1 ∧ p.2 ∈ openSegment ℝ a.2 b.2

theorem memS {a b p : ℝ × ℝ} (h : a.1 = b.1 ∨ a.2 = b.2) : p ∈ segment ℝ a b ↔ S a b p := by
  constructor
  · intro hp
    have h' := Prod.segment_subset a b hp
    rw [segment_eq_Icc', segment_eq_Icc'] at h'
    exact h'
  · rintro ⟨h1, h2⟩
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨p1, p2⟩ := p
    simp only at h h1 h2
    rcases h with rfl | rfl
    · rw [min_self, max_self, Icc_self, mem_singleton_iff] at h1
      subst h1
      rw [← Prod.image_mk_segment_right, segment_eq_Icc']
      exact ⟨p2, h2, rfl⟩
    · rw [min_self, max_self, Icc_self, mem_singleton_iff] at h2
      subst h2
      rw [← Prod.image_mk_segment_left, segment_eq_Icc']
      exact ⟨p1, h1, rfl⟩

theorem memO {a b p : ℝ × ℝ} (h : a.1 = b.1 ∨ a.2 = b.2) :
    p ∈ openSegment ℝ a b ↔ O a b p := by
  constructor
  · intro hp
    exact Prod.openSegment_subset a b hp
  · rintro ⟨h1, h2⟩
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨p1, p2⟩ := p
    simp only at h h1 h2
    rcases h with rfl | rfl
    · rw [openSegment_same, mem_singleton_iff] at h1
      subst h1
      rw [← Prod.image_mk_openSegment_right]
      exact ⟨p2, h2, rfl⟩
    · rw [openSegment_same, mem_singleton_iff] at h2
      subst h2
      rw [← Prod.image_mk_openSegment_left]
      exact ⟨p1, h1, rfl⟩

theorem S_fst {a b p : ℝ × ℝ} (h : a.1 = b.1) (hp : S a b p) : p.1 = a.1 := by
  have h' := hp.1
  rw [← h, min_self, max_self] at h'
  exact le_antisymm h'.2 h'.1

theorem S_snd {a b p : ℝ × ℝ} (h : a.2 = b.2) (hp : S a b p) : p.2 = a.2 := by
  have h' := hp.2
  rw [← h, min_self, max_self] at h'
  exact le_antisymm h'.2 h'.1

theorem S_vert {a b p : ℝ × ℝ} (h : a.1 = b.1) :
    S a b p ↔ p.1 = a.1 ∧ min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2 := by
  constructor
  · intro hp
    exact ⟨S_fst h hp, hp.2.1, hp.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rw [h1, ← h, min_self, max_self]
    exact ⟨le_rfl, le_rfl⟩

theorem O_vert {a b p : ℝ × ℝ} (h : a.1 = b.1) (hne : a ≠ b) :
    O a b p ↔ p.1 = a.1 ∧ min a.2 b.2 < p.2 ∧ p.2 < max a.2 b.2 := by
  have h2 : a.2 ≠ b.2 := fun e => hne (Prod.ext h e)
  unfold O
  rw [← h, openSegment_same, openSegment_eq_Ioo' h2, mem_singleton_iff, mem_Ioo]

theorem endpt_vert {a b p : ℝ × ℝ} (h : a.1 = b.1) (h1 : p.1 = a.1)
    (h2 : p.2 = min a.2 b.2 ∨ p.2 = max a.2 b.2) : p = a ∨ p = b := by
  have e2 : p.2 = a.2 ∨ p.2 = b.2 := by
    rcases h2 with h2 | h2
    · rcases min_choice a.2 b.2 with h3 | h3
      · left; rw [h2, h3]
      · right; rw [h2, h3]
    · rcases max_choice a.2 b.2 with h3 | h3
      · left; rw [h2, h3]
      · right; rw [h2, h3]
  rcases e2 with e2 | e2
  · left; exact Prod.ext h1 e2
  · right; exact Prod.ext (h1.trans h) e2

theorem sep1 {m1 M1 m2 M2 : ℝ} (h1 : m1 < M1) (h2 : m2 < M2)
    (hd : ∀ y, m1 < y → y < M1 → m2 < y → y < M2 → False) : M1 ≤ m2 ∨ M2 ≤ m1 := by
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  obtain ⟨hc1, hc2⟩ := hc
  rcases le_total m1 m2 with h3 | h3 <;> rcases le_total M1 M2 with h4 | h4
  · exact hd ((m2 + M1) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact hd ((m2 + M2) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact hd ((m1 + M1) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact hd ((m1 + M2) / 2) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The hypotheses of the statement, in coordinate form. -/
def Good {ι : Type} (a b : ι → ℝ × ℝ) : Prop :=
  (∀ i, a i ≠ b i) ∧ (∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2) ∧
    (∀ i j, i ≠ j → ∃ p, S (a i) (b i) p ∧ S (a j) (b j) p) ∧
    (∀ i j, i ≠ j → ∀ p, O (a i) (b i) p → O (a j) (b j) p → False)

theorem goodOf {ι : Type} (a b : ι → ℝ × ℝ) (hne : ∀ i, a i ≠ b i)
    (hax : ∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2)
    (hint : ∀ i j, i ≠ j → (segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (openSegment ℝ (a i) (b i)) (openSegment ℝ (a j) (b j))) :
    Good a b := by
  refine ⟨hne, hax, fun i j hij => ?_, fun i j hij p h1 h2 => ?_⟩
  · obtain ⟨p, h1, h2⟩ := hint i j hij
    exact ⟨p, (memS (hax i)).1 h1, (memS (hax j)).1 h2⟩
  · exact Set.disjoint_left.1 (hdisj i j hij) ((memO (hax i)).2 h1) ((memO (hax j)).2 h2)

theorem Good.swap {ι : Type} {a b : ι → ℝ × ℝ} (hg : Good a b) :
    Good (fun i => (a i).swap) (fun i => (b i).swap) := by
  obtain ⟨hne, hax, hS, hO⟩ := hg
  refine ⟨fun i h => hne i (Prod.swap_injective h), fun i => (hax i).symm, ?_, ?_⟩
  · intro i j hij
    obtain ⟨p, h1, h2⟩ := hS i j hij
    exact ⟨p.swap, ⟨h1.2, h1.1⟩, ⟨h2.2, h2.1⟩⟩
  · intro i j hij p h1 h2
    exact hO i j hij p.swap ⟨h1.2, h1.1⟩ ⟨h2.2, h2.1⟩

theorem pairV {ι : Type} {a b : ι → ℝ × ℝ} (hg : Good a b) {i j : ι} (hij : i ≠ j)
    (hi : (a i).1 = (b i).1) (hj : (a j).1 = (b j).1) :
    ∃ w, S (a i) (b i) w ∧ S (a j) (b j) w ∧ w.1 = (a i).1 ∧ w.1 = (a j).1 ∧
      ((max (a i).2 (b i).2 = w.2 ∧ min (a j).2 (b j).2 = w.2) ∨
       (max (a j).2 (b j).2 = w.2 ∧ min (a i).2 (b i).2 = w.2)) := by
  obtain ⟨hne, -, hS, hO⟩ := hg
  obtain ⟨w, hwi, hwj⟩ := hS i j hij
  have hwi' := (S_vert hi).1 hwi
  have hwj' := (S_vert hj).1 hwj
  have hx : (a i).1 = (a j).1 := hwi'.1.symm.trans hwj'.1
  have hli : min (a i).2 (b i).2 < max (a i).2 (b i).2 :=
    min_lt_max.2 (fun e => hne i (Prod.ext hi e))
  have hlj : min (a j).2 (b j).2 < max (a j).2 (b j).2 :=
    min_lt_max.2 (fun e => hne j (Prod.ext hj e))
  have hd : ∀ y, min (a i).2 (b i).2 < y → y < max (a i).2 (b i).2 →
      min (a j).2 (b j).2 < y → y < max (a j).2 (b j).2 → False := by
    intro y h1 h2 h3 h4
    exact hO i j hij ((a i).1, y) ((O_vert hi (hne i)).2 ⟨rfl, h1, h2⟩)
      ((O_vert hj (hne j)).2 ⟨hx, h3, h4⟩)
  refine ⟨w, hwi, hwj, hwi'.1, hwj'.1, ?_⟩
  rcases sep1 hli hlj hd with h | h
  · left; constructor <;> linarith [hwi'.2.1, hwi'.2.2, hwj'.2.1, hwj'.2.2]
  · right; constructor <;> linarith [hwi'.2.1, hwi'.2.2, hwj'.2.1, hwj'.2.2]

theorem coreV {ι : Type} {a b : ι → ℝ × ℝ} (hg : Good a b) {i j : ι} (hij : i ≠ j)
    (hi : (a i).1 = (b i).1) (hj : (a j).1 = (b j).1) :
    ∃ P, (∀ k, S (a k) (b k) P) ∧ (∀ q, S (a i) (b i) q → S (a j) (b j) q → q = P) ∧
      (P = a i ∨ P = b i) ∧ (P = a j ∨ P = b j) := by
  obtain ⟨w, hwi, hwj, hw1, hw1', hc⟩ := pairV hg hij hi hj
  have hu : ∀ q, S (a i) (b i) q → S (a j) (b j) q → q = w := by
    intro q hqi hqj
    have hqi' := (S_vert hi).1 hqi
    have hqj' := (S_vert hj).1 hqj
    apply Prod.ext
    · rw [hqi'.1, hw1]
    · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        linarith [hqi'.2.1, hqi'.2.2, hqj'.2.1, hqj'.2.2]
  refine ⟨w, ?_, hu, ?_, ?_⟩
  · intro k
    by_cases hki : k = i
    · rw [hki]; exact hwi
    by_cases hkj : k = j
    · rw [hkj]; exact hwj
    obtain ⟨u, hu1, hu2⟩ := hg.2.2.1 k i hki
    obtain ⟨v, hv1, hv2⟩ := hg.2.2.1 k j hkj
    rcases hg.2.1 k with hk | hk
    · have hu1' := (S_vert hk).1 hu1
      have hu2' := (S_vert hi).1 hu2
      have hv1' := (S_vert hk).1 hv1
      have hv2' := (S_vert hj).1 hv2
      refine (S_vert hk).2 ⟨?_, ?_, ?_⟩
      · rw [hw1, ← hu2'.1, hu1'.1]
      · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          linarith [hu1'.2.1, hu1'.2.2, hu2'.2.1, hu2'.2.2, hv1'.2.1, hv1'.2.2,
            hv2'.2.1, hv2'.2.2]
      · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          linarith [hu1'.2.1, hu1'.2.2, hu2'.2.1, hu2'.2.2, hv1'.2.1, hv1'.2.2,
            hv2'.2.1, hv2'.2.2]
    · have e1 := S_snd hk hu1
      have e2 := S_snd hk hv1
      have e3 := S_fst hi hu2
      have e4 := S_fst hj hv2
      have huv : u = v := Prod.ext (by rw [e3, e4, ← hw1, hw1']) (by rw [e1, e2])
      have huw : u = w := hu u hu2 (by rw [huv]; exact hv2)
      rw [← huw]; exact hu1
  · apply endpt_vert hi hw1
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; exact h1.symm
    · left; exact h2.symm
  · apply endpt_vert hj hw1'
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact h2.symm
    · right; exact h1.symm

theorem coreH {ι : Type} {a b : ι → ℝ × ℝ} (hg : Good a b) {i j : ι} (hij : i ≠ j)
    (hi : (a i).2 = (b i).2) (hj : (a j).2 = (b j).2) :
    ∃ P, (∀ k, S (a k) (b k) P) ∧ (∀ q, S (a i) (b i) q → S (a j) (b j) q → q = P) ∧
      (P = a i ∨ P = b i) ∧ (P = a j ∨ P = b j) := by
  obtain ⟨P, h1, h2, h3, h4⟩ := coreV hg.swap hij hi hj
  refine ⟨P.swap, fun k => ⟨(h1 k).2, (h1 k).1⟩, fun q hqi hqj => ?_, ?_, ?_⟩
  · have h5 := h2 q.swap ⟨hqi.2, hqi.1⟩ ⟨hqj.2, hqj.1⟩
    rw [← h5, Prod.swap_swap]
  · rcases h3 with h | h
    · left; simp [h]
    · right; simp [h]
  · rcases h4 with h | h
    · left; simp [h]
    · right; simp [h]

theorem core {ι : Type} {a b : ι → ℝ × ℝ} (hg : Good a b) {i j : ι} (hij : i ≠ j)
    (hor : ((a i).1 = (b i).1 ∧ (a j).1 = (b j).1) ∨ ((a i).2 = (b i).2 ∧ (a j).2 = (b j).2)) :
    ∃ P, (∀ k, S (a k) (b k) P) ∧ (∀ q, S (a i) (b i) q → S (a j) (b j) q → q = P) ∧
      (P = a i ∨ P = b i) ∧ (P = a j ∨ P = b j) := by
  rcases hor with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact coreV hg hij hi hj
  · exact coreH hg hij hi hj

theorem threeV {ι : Type} {a b : ι → ℝ × ℝ} (hg : Good a b) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hi : (a i).1 = (b i).1) (hj : (a j).1 = (b j).1)
    (hk : (a k).1 = (b k).1) : False := by
  have li : min (a i).2 (b i).2 < max (a i).2 (b i).2 :=
    min_lt_max.2 (fun e => hg.1 i (Prod.ext hi e))
  have lj : min (a j).2 (b j).2 < max (a j).2 (b j).2 :=
    min_lt_max.2 (fun e => hg.1 j (Prod.ext hj e))
  have lk : min (a k).2 (b k).2 < max (a k).2 (b k).2 :=
    min_lt_max.2 (fun e => hg.1 k (Prod.ext hk e))
  obtain ⟨w1, -, -, -, -, c1⟩ := pairV hg hij hi hj
  obtain ⟨w2, -, -, -, -, c2⟩ := pairV hg hik hi hk
  obtain ⟨w3, -, -, -, -, c3⟩ := pairV hg hjk hj hk
  rcases c1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases c2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases c3 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith

theorem three {ι : Type} {a b : ι → ℝ × ℝ} (hg : Good a b) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k)
    (hor : ((a i).1 = (b i).1 ∧ (a j).1 = (b j).1 ∧ (a k).1 = (b k).1) ∨
      ((a i).2 = (b i).2 ∧ (a j).2 = (b j).2 ∧ (a k).2 = (b k).2)) : False := by
  rcases hor with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
  · exact threeV hg hij hik hjk hi hj hk
  · exact threeV hg.swap hij hik hjk hi hj hk

theorem pigeon3 {ι : Type} {a b : ι → ℝ × ℝ} (hg : Good a b) {i j k : ι} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ x y, x ≠ y ∧
      (((a x).1 = (b x).1 ∧ (a y).1 = (b y).1) ∨ ((a x).2 = (b x).2 ∧ (a y).2 = (b y).2)) := by
  rcases hg.2.1 i with h1 | h1 <;> rcases hg.2.1 j with h2 | h2 <;>
    rcases hg.2.1 k with h3 | h3 <;>
    first
    | exact ⟨i, j, hij, Or.inl ⟨h1, h2⟩⟩
    | exact ⟨i, j, hij, Or.inr ⟨h1, h2⟩⟩
    | exact ⟨i, k, hik, Or.inl ⟨h1, h3⟩⟩
    | exact ⟨i, k, hik, Or.inr ⟨h1, h3⟩⟩
    | exact ⟨j, k, hjk, Or.inl ⟨h2, h3⟩⟩
    | exact ⟨j, k, hjk, Or.inr ⟨h2, h3⟩⟩

theorem partnerAux {ι : Type} {a b : ι → ℝ × ℝ} (hg : Good a b) {k x y z : ι}
    (hkx : k ≠ x) (hky : k ≠ y) (hkz : k ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ l, k ≠ l ∧
      (((a k).1 = (b k).1 ∧ (a l).1 = (b l).1) ∨ ((a k).2 = (b k).2 ∧ (a l).2 = (b l).2)) := by
  rcases hg.2.1 k with h0 | h0 <;> rcases hg.2.1 x with h1 | h1 <;>
    rcases hg.2.1 y with h2 | h2 <;> rcases hg.2.1 z with h3 | h3 <;>
    first
    | exact ⟨x, hkx, Or.inl ⟨h0, h1⟩⟩
    | exact ⟨x, hkx, Or.inr ⟨h0, h1⟩⟩
    | exact ⟨y, hky, Or.inl ⟨h0, h2⟩⟩
    | exact ⟨y, hky, Or.inr ⟨h0, h2⟩⟩
    | exact ⟨z, hkz, Or.inl ⟨h0, h3⟩⟩
    | exact ⟨z, hkz, Or.inr ⟨h0, h3⟩⟩
    | exact (three hg hxy hxz hyz (Or.inl ⟨h1, h2, h3⟩)).elim
    | exact (three hg hxy hxz hyz (Or.inr ⟨h1, h2, h3⟩)).elim

theorem partner4 {a b : Fin 4 → ℝ × ℝ} (hg : Good a b) (k : Fin 4) :
    ∃ l, k ≠ l ∧
      (((a k).1 = (b k).1 ∧ (a l).1 = (b l).1) ∨ ((a k).2 = (b k).2 ∧ (a l).2 = (b l).2)) := by
  fin_cases k
  · exact partnerAux hg (x := 1) (y := 2) (z := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact partnerAux hg (x := 0) (y := 2) (z := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact partnerAux hg (x := 0) (y := 1) (z := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact partnerAux hg (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

end OMA.P_arxiv_2610_05838

open OMA.P_arxiv_2610_05838 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_05838.main := by
  constructor
  · intro a b hne hax hint hdisj
    have hg : Good a b := goodOf a b hne hax hint hdisj
    obtain ⟨x, y, hxy, hor⟩ := pigeon3 hg (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (by decide)
    obtain ⟨P, hall, hu, -, -⟩ := core hg hxy hor
    exact ⟨P, fun i => (memS (hax i)).2 (hall i),
      fun q hq => hu q ((memS (hax x)).1 (hq x)) ((memS (hax y)).1 (hq y))⟩
  · intro a b hne hax hint hdisj
    have hg : Good a b := goodOf a b hne hax hint hdisj
    obtain ⟨l0, hl0, hor0⟩ := partner4 hg 0
    obtain ⟨P, hall, hu, -, -⟩ := core hg hl0 hor0
    refine ⟨P, fun k => ⟨(memS (hax k)).2 (hall k), ?_⟩,
      fun q hq => hu q ((memS (hax 0)).1 (hq 0)) ((memS (hax l0)).1 (hq l0))⟩
    obtain ⟨l, hl, hor⟩ := partner4 hg k
    obtain ⟨P', -, hu', hend, -⟩ := core hg hl hor
    rw [hu' P (hall k) (hall l)]
    exact hend
