module

public import GITheory.Auxiliary.Residue.Conjugation

@[expose] public section

/-!
# The two commutants as one prescription

The right actions are genuine after passing to the commutants.
The shift by the target occurs only in the target evaluation,
on the second summand. All left multiplications occur among the
first summand and their evaluations do not change.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

variable {G H : Type*} [Group G] [Group H]

open Commutant

namespace Family

variable (E : Family F G M)
variable (B : Family F H M) (u : Mˣ)

abbrev params := algebra E.coeff × algebra B.coeff

def parameters [Finite M] : LinearRight F (G × H) (E.params B) where
  act g := (E.action.act g.1).prodMap (B.action.act g.2)
  act_one x := Prod.ext (E.action.act_one x.1) (B.action.act_one x.2)
  act_mul g h x := Prod.ext (E.action.act_mul g.1 h.1 x.1) (B.action.act_mul g.2 h.2 x.2)

def fst := (algebra E.coeff).val.toLinearMap.comp (LinearMap.fst F (algebra E.coeff) (algebra B.coeff))

def snd := (algebra B.coeff).val.toLinearMap.comp (LinearMap.snd F (algebra E.coeff) (algebra B.coeff))

variable [Finite M]

def rule : Rule F (G × H) (E.params B) (End F M) (End F M) where
  action := E.parameters B
  left := E.fst B + E.snd B
  right := E.fst B + (rotate F u).comp (E.snd B)

theorem unital : (E.rule B u).Unital := by
  refine ⟨(1,0),?_,?_,fun g => Prod.ext ?_ (B.action.act g.2 |>.map_zero)⟩
  · exact add_zero (1 : End F M)
  · change (1 : End F M) + rotate F u 0 = 1
    rw [map_zero,add_zero]
  · exact Subtype.ext (rotate.identity (E.lift g.1))

theorem initial (t : E.params B) : (E.rule B u).left t = t.1.val + t.2.val := rfl

theorem final (g : G × H) (t : E.params B) :
    (E.rule B u).right ((E.rule B u).action.act g t) =
      rotate F (E.lift g.1) t.1.val + rotate F (B.lift g.2*u) t.2.val := by
  rw [rotate.product]; rfl

def obeys (C : Subalgebra F M) (p : Mˣ) (f : End F M) :=
  ∀ t ∈ algebra C, ∀ x, f (t x) = rotate F p t (f x)

theorem implements (g : G × H) (f : End F M) :
    (E.rule B u).Implements g f ↔ Function.Bijective f ∧
      obeys E.coeff (E.lift g.1) f ∧ obeys B.coeff (B.lift g.2*u) f := by
  constructor
  · intro h
    have aux (t : E.params B) (x : M) :
        f ((t.1.val+t.2.val) x) =
        (rotate F (E.lift g.1) t.1.val + rotate F (B.lift g.2*u) t.2.val) (f x) := by
      rw [← E.initial B u,← E.final B u]
      exact h.2 t x
    exact ⟨h.1,fun t ht x => by simpa using aux (⟨t,ht⟩,0) x,
      fun t ht x => by simpa using aux (0,⟨t,ht⟩) x⟩
  · rintro ⟨hf,h₁,h₂⟩
    refine ⟨hf,fun t x => ?_⟩
    change f ((E.rule B u).left t x) = (E.rule B u).right ((E.rule B u).action.act g t) (f x)
    rw [initial,final,LinearMap.add_apply,map_add,h₁ _ t.1.property,h₂ _ t.2.property,
      LinearMap.add_apply]

end Family

end GI.Auxiliary.Residue
