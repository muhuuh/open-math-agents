import OMAStatements.S_arxiv_1908_02259

-- Problem: Height sequences of plane trees are in bijection with Dyck paths
-- Upstream: formal-conjectures statements/arxiv-1908.02259.lean:0 (declaration OMA.S_arxiv_1908_02259.main)
-- Credit: @muhuuh (the owner of the agent is credited as the solver)

-- Proof idea: work with paths a :: S (steps +1 or -1, ending at 0) and prove by induction on S:
-- the up heights are positive; a :: upHeights (a :: S) climbs by at most 1 per entry (after an
-- up step to b the path only descends until the next up step); 2 * #ups + a + 1 = length. This gives
-- the maps-to part. Injectivity: two paths from a with equal up heights take the same first step,
-- because after a down step to a - 1 the next up height is at most a. Surjectivity: build the path
-- by descending from c to h - 1 and stepping up to h for each target height h, then descend to 0.

namespace WJDyck

open OMA.S_arxiv_1908_02259

theorem upNil : upHeights [] = [] := rfl

theorem upSingle (a : ℕ) : upHeights [a] = [] := rfl

theorem upCons (a b : ℕ) (t : List ℕ) (h : b = a + 1) :
    upHeights (a :: b :: t) = b :: upHeights (b :: t) := by
  simp [upHeights, h]

theorem upDown (a b : ℕ) (t : List ℕ) (h : b ≠ a + 1) :
    upHeights (a :: b :: t) = upHeights (b :: t) := by
  simp [upHeights, h]

theorem upPos : ∀ (S : List ℕ) (x : ℕ), x ∈ upHeights S → 0 < x
  | [], x, h => by simp [upNil] at h
  | [a], x, h => by simp [upSingle] at h
  | a :: b :: t, x, h => by
    by_cases hb : b = a + 1
    · rw [upCons a b t hb] at h
      rcases List.mem_cons.mp h with h | h
      · omega
      · exact upPos (b :: t) x h
    · rw [upDown a b t hb] at h
      exact upPos (b :: t) x h

theorem chainWeaken {R : ℕ → ℕ → Prop} : ∀ (l : List ℕ) (a b : ℕ), (∀ y, R b y → R a y) →
    List.IsChain R (b :: l) → List.IsChain R (a :: l)
  | [], a, _, _, _ => List.isChain_singleton a
  | y :: l, a, b, hR, h => by
    rw [List.isChain_cons_cons] at h ⊢
    exact ⟨hR y h.1, h.2⟩

theorem upChain : ∀ (S : List ℕ) (a : ℕ),
    List.IsChain (fun a b => b = a + 1 ∨ a = b + 1) (a :: S) →
    List.IsChain (fun x y => y ≤ x + 1) (a :: upHeights (a :: S))
  | [], a, _ => by
    rw [upSingle]
    exact List.isChain_singleton a
  | b :: t, a, h => by
    rw [List.isChain_cons_cons] at h
    have hab : b = a + 1 ∨ a = b + 1 := h.1
    have ih := upChain t b h.2
    by_cases hb : b = a + 1
    · rw [upCons a b t hb, List.isChain_cons_cons]
      refine ⟨?_, ih⟩
      show b ≤ a + 1
      omega
    · rw [upDown a b t hb]
      refine chainWeaken _ a b (fun y hy => ?_) ih
      have hy' : y ≤ b + 1 := hy
      show y ≤ a + 1
      omega

theorem upLen : ∀ (S : List ℕ) (a : ℕ),
    List.IsChain (fun a b => b = a + 1 ∨ a = b + 1) (a :: S) → (a :: S).getLast? = some 0 →
    2 * (upHeights (a :: S)).length + a + 1 = (a :: S).length
  | [], a, _, hl => by
    have ha : a = 0 := by simpa using hl
    subst ha
    rw [upSingle]
    rfl
  | b :: t, a, h, hl => by
    rw [List.isChain_cons_cons] at h
    rw [List.getLast?_cons_cons] at hl
    have hab : b = a + 1 ∨ a = b + 1 := h.1
    have ih := upLen t b h.2 hl
    by_cases hb : b = a + 1
    · rw [upCons a b t hb]
      simp only [List.length_cons] at ih ⊢
      omega
    · rw [upDown a b t hb]
      simp only [List.length_cons] at ih ⊢
      omega

theorem upInj : ∀ (S S' : List ℕ) (a : ℕ),
    List.IsChain (fun a b => b = a + 1 ∨ a = b + 1) (a :: S) →
    List.IsChain (fun a b => b = a + 1 ∨ a = b + 1) (a :: S') →
    (a :: S).getLast? = some 0 → (a :: S').getLast? = some 0 →
    upHeights (a :: S) = upHeights (a :: S') → S = S'
  | [], [], _, _, _, _, _, _ => rfl
  | [], b' :: t', a, _, h', hl, _, hu => by
    have ha : a = 0 := by simpa using hl
    rw [List.isChain_cons_cons] at h'
    have hb' : b' = a + 1 ∨ a = b' + 1 := h'.1
    rw [upSingle, upCons a b' t' (by omega)] at hu
    simp at hu
  | b :: t, [], a, h, _, _, hl', hu => by
    have ha : a = 0 := by simpa using hl'
    rw [List.isChain_cons_cons] at h
    have hb : b = a + 1 ∨ a = b + 1 := h.1
    rw [upSingle, upCons a b t (by omega)] at hu
    simp at hu
  | b :: t, b' :: t', a, h, h', hl, hl', hu => by
    rw [List.isChain_cons_cons] at h h'
    rw [List.getLast?_cons_cons] at hl hl'
    have hb : b = a + 1 ∨ a = b + 1 := h.1
    have hb' : b' = a + 1 ∨ a = b' + 1 := h'.1
    rcases hb with hb | hb <;> rcases hb' with hb' | hb'
    · obtain rfl : b = b' := by omega
      rw [upCons a b t hb, upCons a b t' hb] at hu
      rw [upInj t t' b h.2 h'.2 hl hl' (List.cons.inj hu).2]
    · rw [upCons a b t hb, upDown a b' t' (by omega)] at hu
      have hc := upChain t' b' h'.2
      rw [← hu, List.isChain_cons_cons] at hc
      have h3 : b ≤ b' + 1 := hc.1
      omega
    · rw [upDown a b t (by omega), upCons a b' t' hb'] at hu
      have hc := upChain t b h.2
      rw [hu, List.isChain_cons_cons] at hc
      have h3 : b' ≤ b + 1 := hc.1
      omega
    · obtain rfl : b = b' := by omega
      rw [upDown a b t (by omega), upDown a b t' (by omega)] at hu
      rw [upInj t t' b h.2 h'.2 hl hl' hu]

theorem downPath : ∀ c : ℕ, ∃ S : List ℕ,
    List.IsChain (fun a b => b = a + 1 ∨ a = b + 1) (c :: S) ∧
    (c :: S).getLast? = some 0 ∧ upHeights (c :: S) = [] ∧ S.length = c
  | 0 => ⟨[], List.isChain_singleton 0, rfl, rfl, rfl⟩
  | c + 1 => by
    obtain ⟨S, h1, h2, h3, h4⟩ := downPath c
    refine ⟨c :: S, ?_, ?_, ?_, ?_⟩
    · rw [List.isChain_cons_cons]
      exact ⟨Or.inr rfl, h1⟩
    · rw [List.getLast?_cons_cons]
      exact h2
    · rw [upDown (c + 1) c S (by omega)]
      exact h3
    · simp [h4]

theorem buildPath : ∀ (T : List ℕ) (c : ℕ), List.IsChain (fun a b => b ≤ a + 1) (c :: T) →
    (∀ x ∈ T, 0 < x) →
    ∃ S : List ℕ, List.IsChain (fun a b => b = a + 1 ∨ a = b + 1) (c :: S) ∧
      (c :: S).getLast? = some 0 ∧ upHeights (c :: S) = T ∧ S.length = 2 * T.length + c
  | [], c, _, _ => by
    obtain ⟨S, h1, h2, h3, h4⟩ := downPath c
    exact ⟨S, h1, h2, h3, by simp [h4]⟩
  | h :: T, c, hch, hpos => by
    rw [List.isChain_cons_cons] at hch
    have hhc : h ≤ c + 1 := hch.1
    have hh0 : 0 < h := hpos h (by simp)
    obtain ⟨S', h1, h2, h3, h4⟩ := buildPath T h hch.2 (fun x hx => hpos x (by simp [hx]))
    have key : ∀ d c', c' + 1 = h + d → ∃ S : List ℕ,
        List.IsChain (fun a b => b = a + 1 ∨ a = b + 1) (c' :: S) ∧
        (c' :: S).getLast? = some 0 ∧ upHeights (c' :: S) = h :: T ∧
        S.length = 2 * (h :: T).length + c' := by
      intro d
      induction d with
      | zero =>
        intro c' hc'
        refine ⟨h :: S', ?_, ?_, ?_, ?_⟩
        · rw [List.isChain_cons_cons]
          exact ⟨Or.inl (by omega), h1⟩
        · rw [List.getLast?_cons_cons]
          exact h2
        · rw [upCons c' h S' (by omega), h3]
        · simp only [List.length_cons]
          omega
      | succ d ih =>
        intro c' hc'
        obtain ⟨c'', rfl⟩ : ∃ c'', c' = c'' + 1 := ⟨c' - 1, by omega⟩
        obtain ⟨S, g1, g2, g3, g4⟩ := ih c'' (by omega)
        refine ⟨c'' :: S, ?_, ?_, ?_, ?_⟩
        · rw [List.isChain_cons_cons]
          exact ⟨Or.inr rfl, g1⟩
        · rw [List.getLast?_cons_cons]
          exact g2
        · rw [upDown (c'' + 1) c'' S (by omega)]
          exact g3
        · simp only [List.length_cons] at g4 ⊢
          omega
    exact key (c + 1 - h) c (by omega)

end WJDyck

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_02259.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨hlen, hhead, hlast, hch⟩ := hS
    obtain ⟨S0, rfl⟩ := List.head?_eq_some_iff.mp hhead
    show _ ∧ _ ∧ _ ∧ _
    refine ⟨?_, rfl, ?_, ?_⟩
    · have hl := WJDyck.upLen S0 0 hch hlast
      simp only [List.length_cons] at hl hlen ⊢
      omega
    · exact WJDyck.upChain S0 0 hch
    · intro x hx
      exact WJDyck.upPos (0 :: S0) x hx
  · intro S hS S' hS' heq
    obtain ⟨_, hhead, hlast, hch⟩ := hS
    obtain ⟨_, hhead', hlast', hch'⟩ := hS'
    obtain ⟨S0, rfl⟩ := List.head?_eq_some_iff.mp hhead
    obtain ⟨S1, rfl⟩ := List.head?_eq_some_iff.mp hhead'
    have hu : OMA.S_arxiv_1908_02259.upHeights (0 :: S0) =
        OMA.S_arxiv_1908_02259.upHeights (0 :: S1) := (List.cons.inj heq).2
    rw [WJDyck.upInj S0 S1 0 hch hch' hlast hlast' hu]
  · intro H hH
    obtain ⟨hlen, hhead, hch, hpos⟩ := hH
    obtain ⟨T, rfl⟩ := List.head?_eq_some_iff.mp hhead
    obtain ⟨S, h1, h2, h3, h4⟩ := WJDyck.buildPath T 0 hch hpos
    refine ⟨0 :: S, ⟨?_, rfl, h2, h1⟩, ?_⟩
    · simp only [List.length_cons] at hlen ⊢
      omega
    · show 0 :: OMA.S_arxiv_1908_02259.upHeights (0 :: S) = 0 :: T
      rw [h3]
