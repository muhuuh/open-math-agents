import OMAStatements.S_mo_489579
import Mathlib

namespace OMA.P_mo_489579

open CategoryTheory OMA.S_mo_489579

variable {C : Type} [Category.{0} C] (M : CategoryTheory.Monad C)
  (F : OrthogonalFactorizationSystem C)

theorem map_spec {X Y : C} (f : X ⟶ Y) :
    softenedUnitApp M F X ≫ softenedMap M F f = f ≫ softenedUnitApp M F Y ∧
    softenedMap M F f ≫ softenedRightApp M F Y = softenedRightApp M F X ≫ M.map f :=
  Classical.choose_spec
    (F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F Y)
      (unitFac M F X).hi (unitFac M F Y).hp
      (f ≫ softenedUnitApp M F Y) (softenedRightApp M F X ≫ M.map f) (by
        rw [← Category.assoc, (unitFac M F X).fac, ← M.η.naturality f,
          ← (unitFac M F Y).fac, Category.assoc]; rfl)).exists

theorem fac (X : C) : softenedUnitApp M F X ≫ softenedRightApp M F X = M.η.app X :=
  (unitFac M F X).fac

/-- Two fillers of the square of `l_X` against `r_X`-type data agree when one is invertible. -/
theorem key (X : C) (φ ψ : softenedObj M F X ⟶ softenedObj M F (softenedObj M F X)) [IsIso φ]
    (h1 : softenedUnitApp M F X ≫ ψ = softenedUnitApp M F X ≫ φ)
    (s : softenedObj M F (softenedObj M F X) ⟶ M.obj X)
    (hφ : φ ≫ s = softenedRightApp M F X) (hψ : ψ ≫ s = softenedRightApp M F X) : ψ = φ := by
  have hs : s = inv φ ≫ softenedRightApp M F X := by rw [← hφ, IsIso.inv_hom_id_assoc]
  have huniq := F.uniqueLift (softenedUnitApp M F X) (softenedRightApp M F X)
    (unitFac M F X).hi (unitFac M F X).hp (softenedUnitApp M F X) (softenedRightApp M F X) rfl
  have he : ψ ≫ inv φ = 𝟙 _ := by
    apply huniq.unique
    · constructor
      · rw [← Category.assoc, h1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      · rw [Category.assoc, ← hs, hψ]
    · constructor
      · rw [Category.comp_id]
      · rw [Category.id_comp]
  calc ψ = ψ ≫ inv φ ≫ φ := by rw [IsIso.inv_hom_id, Category.comp_id]
    _ = φ := by rw [← Category.assoc, he, Category.id_comp]

theorem l_comp (X : C) :
    softenedUnitApp M F X ≫ softenedMap M F (softenedUnitApp M F X) =
      softenedUnitApp M F X ≫ softenedUnitApp M F (softenedObj M F X) :=
  (map_spec M F (softenedUnitApp M F X)).1

theorem al_comp_s (X : C) :
    softenedUnitApp M F (softenedObj M F X) ≫ (softenedRightApp M F (softenedObj M F X) ≫
      M.map (softenedRightApp M F X) ≫ M.μ.app X) = softenedRightApp M F X := by
  rw [← Category.assoc, fac, ← Category.assoc, ← M.η.naturality, Category.assoc,
    Monad.left_unit]
  exact Category.comp_id _

theorem be_comp_s (X : C) :
    softenedMap M F (softenedUnitApp M F X) ≫ (softenedRightApp M F (softenedObj M F X) ≫
      M.map (softenedRightApp M F X) ≫ M.μ.app X) = softenedRightApp M F X := by
  rw [← Category.assoc, (map_spec M F (softenedUnitApp M F X)).2, Category.assoc,
    ← Category.assoc (M.map (softenedUnitApp M F X)), ← M.map_comp, fac, Monad.right_unit]
  exact Category.comp_id _

/-- The inverse of `l_(M^F X)`, given that it is invertible. -/
noncomputable def mu (hiso : ∀ X : C, IsIso (softenedUnitApp M F (softenedObj M F X))) (X : C) :
    softenedObj M F (softenedObj M F X) ⟶ softenedObj M F X :=
  @inv C _ _ _ (softenedUnitApp M F (softenedObj M F X)) (hiso X)

theorem al_mu (hiso : ∀ X : C, IsIso (softenedUnitApp M F (softenedObj M F X))) (X : C) :
    softenedUnitApp M F (softenedObj M F X) ≫ mu M F hiso X = 𝟙 _ :=
  @IsIso.hom_inv_id C _ _ _ _ (hiso X)

theorem mu_al (hiso : ∀ X : C, IsIso (softenedUnitApp M F (softenedObj M F X))) (X : C) :
    mu M F hiso X ≫ softenedUnitApp M F (softenedObj M F X) = 𝟙 _ :=
  @IsIso.inv_hom_id C _ _ _ _ (hiso X)

theorem smap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    softenedMap M F (f ≫ g) = softenedMap M F f ≫ softenedMap M F g :=
  (softenedFunctor M F).map_comp f g

theorem smap_id (X : C) : softenedMap M F (𝟙 X) = 𝟙 _ :=
  (softenedFunctor M F).map_id X

end OMA.P_mo_489579

open CategoryTheory OMA.S_mo_489579 OMA.P_mo_489579 in
theorem OMA.solution : type_of% @OMA.S_mo_489579.main := by
  intro C _ M F _ hyp
  have heq : ∀ X : C, softenedUnitApp M F (softenedObj M F X) =
      softenedMap M F (softenedUnitApp M F X) := by
    intro X
    rcases hyp with ha | hb
    · have : IsIso (softenedUnitApp M F (softenedObj M F X)) := ha X
      exact (key M F X _ _ (l_comp M F X) _ (al_comp_s M F X) (be_comp_s M F X)).symm
    · have : IsIso (softenedMap M F (softenedUnitApp M F X)) := hb X
      exact key M F X _ _ (l_comp M F X).symm _ (be_comp_s M F X) (al_comp_s M F X)
  have hiso : ∀ X : C, IsIso (softenedUnitApp M F (softenedObj M F X)) := by
    intro X
    rcases hyp with ha | hb
    · exact ha X
    · rw [heq X]; exact hb X
  have hmap : ∀ X : C, softenedMap M F (mu M F hiso X) = mu M F hiso (softenedObj M F X) := by
    intro X
    calc softenedMap M F (mu M F hiso X)
        = (mu M F hiso (softenedObj M F X) ≫
            softenedUnitApp M F (softenedObj M F (softenedObj M F X))) ≫
            softenedMap M F (mu M F hiso X) := by
          rw [mu_al, Category.id_comp]
      _ = mu M F hiso (softenedObj M F X) ≫
            (softenedMap M F (softenedUnitApp M F (softenedObj M F X)) ≫
            softenedMap M F (mu M F hiso X)) := by
          rw [Category.assoc, heq (softenedObj M F X)]
      _ = mu M F hiso (softenedObj M F X) := by
          rw [← smap_comp, al_mu, smap_id, Category.comp_id]
  refine ⟨{
    μ := { app := fun X => mu M F hiso X
           naturality := ?_ }
    assoc := ?_
    left_unit := ?_
    right_unit := ?_
    idempotent := ?_ }⟩
  · intro X Y f
    show softenedMap M F (softenedMap M F f) ≫ mu M F hiso Y = mu M F hiso X ≫ softenedMap M F f
    calc softenedMap M F (softenedMap M F f) ≫ mu M F hiso Y
        = (mu M F hiso X ≫ softenedUnitApp M F (softenedObj M F X)) ≫
            softenedMap M F (softenedMap M F f) ≫ mu M F hiso Y := by
          rw [mu_al, Category.id_comp]
      _ = mu M F hiso X ≫ (softenedUnitApp M F (softenedObj M F X) ≫
            softenedMap M F (softenedMap M F f)) ≫ mu M F hiso Y := by
          simp only [Category.assoc]
      _ = mu M F hiso X ≫ (softenedMap M F f ≫
            softenedUnitApp M F (softenedObj M F Y)) ≫ mu M F hiso Y := by
          rw [(map_spec M F (softenedMap M F f)).1]
      _ = mu M F hiso X ≫ softenedMap M F f := by
          rw [Category.assoc, al_mu, Category.comp_id]
  · intro X
    show softenedMap M F (mu M F hiso X) ≫ mu M F hiso X =
      mu M F hiso (softenedObj M F X) ≫ mu M F hiso X
    rw [hmap]
  · intro X
    exact al_mu M F hiso X
  · intro X
    show softenedMap M F (softenedUnitApp M F X) ≫ mu M F hiso X = 𝟙 _
    rw [← heq X]
    exact al_mu M F hiso X
  · intro X
    exact ⟨⟨_, mu_al M F hiso X, al_mu M F hiso X⟩⟩
