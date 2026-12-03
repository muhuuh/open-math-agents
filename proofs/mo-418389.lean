import OMAStatements.S_mo_418389
import Mathlib

namespace OMA.P_mo_418389

open CategoryTheory CategoryTheory.Limits

universe u

/-- The free algebra functor reflects isomorphisms: if `T f` is invertible, then `f` is the
base change of `T f` along the unit (the unit square is a pullback), hence invertible. -/
theorem free_reflects {C : Type u} [SmallCategory C] (T : Monad (Cᵒᵖ ⥤ Type u))
    (hη : ∀ ⦃X Y : Cᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      IsPullback f (T.η.app X) (T.η.app Y) (T.map f)) :
    T.free.ReflectsIsomorphisms := by
  constructor
  intro X Y f hf
  have h2 : IsIso (T.map f) := inferInstanceAs (IsIso ((Monad.forget T).map (T.free.map f)))
  exact (hη f).isIso_fst_of_isIso h2

/-- The free algebra functor preserves equalizers: `T` preserves them (equalizer diagrams are
connected) and the forgetful functor creates limits. -/
theorem free_preserves {C : Type u} [SmallCategory C] (T : Monad (Cᵒᵖ ⥤ Type u))
    (hT : ∀ (J : Type u) [SmallCategory J] [IsConnected J],
      PreservesLimitsOfShape J T.toFunctor) :
    PreservesLimitsOfShape WalkingParallelPair T.free := by
  have : IsConnected (AsSmall.{u} WalkingParallelPair) :=
    isConnected_of_equivalent AsSmall.equiv
  have : PreservesLimitsOfShape (AsSmall.{u} WalkingParallelPair) T.toFunctor := hT _
  have h3 : PreservesLimitsOfShape WalkingParallelPair T.toFunctor :=
    preservesLimitsOfShape_of_equiv AsSmall.equiv.symm _
  have : PreservesLimitsOfShape WalkingParallelPair (T.free ⋙ T.forget) := h3
  constructor
  intro K
  exact preservesLimit_of_reflects_of_preserves T.free T.forget

end OMA.P_mo_418389

theorem OMA.solution : type_of% @OMA.S_mo_418389.main := by
  intro C _ T hT hη _
  have := OMA.P_mo_418389.free_reflects T hη
  have := OMA.P_mo_418389.free_preserves T hT
  have : CategoryTheory.Comonad.PreservesLimitOfIsCoreflexivePair T.free :=
    ⟨fun _ _ _ _ _ => inferInstance⟩
  exact (CategoryTheory.Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms
    T.adj).eqv
