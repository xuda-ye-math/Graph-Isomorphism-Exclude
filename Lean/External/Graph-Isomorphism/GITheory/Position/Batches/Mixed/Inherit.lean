module

public import GITheory.Position.Batches.Mixed.Equivalence
public import GITheory.Position.Batches.Recursive

@[expose] public section

/-!
# Inheritance of the disjoint-local commutation condition

Transport the complement action to the smaller ambient group. A pair
of disjoint local elements there extends to disjoint local elements
of the parent. Their chosen operators still commute after restriction
to the cyclic subspace.
-/

namespace GI.Position.Batches

open Module GI.FiniteAlgebra

variable {H L F V C : Type*} [Field F] [Group H] [Group L] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]

def Context.pullback (D : Context F H V C) (φ : L →* H) : Context F L V C where
  action := D.action.comap φ
  one x := by
    change D.action.act (φ 1) x = x
    rw [map_one,D.one]
  commutes g := D.commutes (φ g)

namespace Mixed.Layout

universe v
variable {G X : Type v} {ι : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] (A : Layout G X ι) (B : Finset X)
  (D : Context F A.ambient V C) {U : Submodule F V} {x : U}
  (hu : U = D.orbitSpan (A.complement B) x.val)
  {C' : Type*} [Ring C'] [Algebra F C'] [Module C'ᵐᵒᵖ U] [IsScalarTower F C'ᵐᵒᵖ U]
  (D' : Context F (A.complement B) U C')

theorem inherit_local (hc : A.LocalCommutes D)
    (he : D'.action = D.restriction hu) :
    (A.shrink B).LocalCommutes (D'.pullback (A.retainedEquiv B).symm.toMonoidHom) := by
  intro I J h g hg hlg v hv hlv y
  have hd : Disjoint (I.map (Function.Embedding.subtype _)) (J.map (Function.Embedding.subtype _)) := by
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j,hj',e⟩ := Finset.mem_map.mp hj
    exact Finset.disjoint_left.mp h hi' ((show j = i from Subtype.ext e) ▸ hj')
  have ht := hc _ _ hd _ (A.retained_support B I g hg) (A.retained_local B g hlg)
    _ (A.retained_support B J v hv) (A.retained_local B v hlv)
  change D'.action.act ((A.retainedEquiv B).symm g)
    (D'.action.act ((A.retainedEquiv B).symm v) y) = D'.action.act ((A.retainedEquiv B).symm v)
    (D'.action.act ((A.retainedEquiv B).symm g) y)
  rw [he]
  exact D.restriction_commutes hu ht y

end Mixed.Layout
end GI.Position.Batches
