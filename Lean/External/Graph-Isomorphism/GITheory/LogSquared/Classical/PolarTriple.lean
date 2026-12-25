module

public import GITheory.LogSquared.Classical.PolarEmbedding
public import GITheory.LogSquared.Classical.PolarHeads

@[expose] public section

/-!
# Three successive orthogonal splittings
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open GI.Height.OuterBudget.Quad
noncomputable section

variable (P : Plane Q) (S : Plane P.tail) (T : Plane S.tail)

def triple : Frame (V := ↥T.rest) Q T.tail where
  x := P
  y := outer P S
  z := outer P (outer S T)
  xy := S.u.property
  yx := (inner_mem P S).2
  xz := T.u.val.property
  zx := (inner_mem P _).1
  yz := outer_mem P S T.v.val T.v.property
  zy := outer_mem P (outer S T) S.u (inner_mem S T).1
  i := P.rest.subtype.comp (S.rest.subtype.comp T.rest.subtype)
  value _ := rfl
  px v := v.val.val.property
  py v := outer_mem P S v.val.val v.val.property
  pz v := outer_mem P (outer S T) _ (outer_mem S T _ v.property)
  H := (extend P).comp ((extend S).comp (extend T))
  action h v := by
    change (extend P (extend S (extend T h))).val v.val.val.val = (h.val v).val.val.val
    rw [extend_rest,extend_rest,extend_rest]
  fixed h := by
    refine ⟨extend_u P _,extend_v P _,?_,?_,?_⟩
    · change (extend P (extend S (extend T h))).val S.u.val = _
      rw [extend_rest,extend_u]
      rfl
    · change (extend P (extend S (extend T h))).val T.u.val.val = _
      rw [extend_rest,extend_rest,extend_u]
      rfl
    change (extend P (extend S (extend T h))).val T.v.val.val = _
    rw [extend_rest,extend_rest,extend_v]
    rfl

theorem three_planes [Finite F] [Finite W] (hq : Q.polarBilin.Nondegenerate)
    (hd : 13 ≤ Module.finrank F W) :
    ∃ (P : Plane Q) (S : Plane P.tail) (T : Plane S.tail),
      T.tail.polarBilin.Nondegenerate ∧ Module.finrank F W = 6 + Module.finrank F T.rest := by
  obtain ⟨P⟩ := plane (Levi.radical hq) (by omega)
  have hp := Levi.tail_nondeg P hq
  have ep := P.dimension
  obtain ⟨S⟩ := plane (Levi.radical hp) (by omega)
  have hs := Levi.tail_nondeg S hp
  have es := S.dimension
  obtain ⟨T⟩ := plane (Levi.radical hs) (by omega)
  have et := T.dimension
  exact ⟨P,S,T,Levi.tail_nondeg T hs,by omega⟩

end

end GI.LogSquared.Classical.Polar
