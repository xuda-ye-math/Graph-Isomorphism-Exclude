module

public import GIReduce.Vector.Affine.Digit.Test

@[expose] public section
set_option Elab.async false
set_option backward.proofsInPublic true

/-!
# Short action on scalar digit cosets

The orbit search compares cosets by sifting against the computed
digit generators. Its domain has size at most the row count times
the maximum prime divisor allowed by the composition bound.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Restriction

open GI.FiniteAlgebra.Transport

variable [DecidableEq P] {C : N.Restriction} {v : N.V}

namespace Problem.Violation

variable {T : C.Problem v} (z : T.Violation)

open GI.Position.Batches

abbrev Tag := T.S ⧸ z.D

def equality : DecidableEq z.Tag :=
  cosetEq z.D ((N.domain.restrict T.S).member (z.digit.gens.map z.L.subtype))
    (by intro g; rw [Service.Domain.member_iff,listGroup_map])

def tag (g : T.S) : z.Tag := (cosets z.D).act (QuotientGroup.mk 1) g

def reps : List T.S :=
  let _ := z.equality
  Sift.stages (cosets z.D) (QuotientGroup.mk 1)
    (asMembers T.S T.gens rfl) (max 1 d * N.dimension)

theorem complete (x : z.Tag) : x ∈ z.reps.map z.tag := by
  let _ := z.equality
  let _ := Fintype.ofFinite z.Tag
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  have he : z.tag g⁻¹ = QuotientGroup.mk g := by rw [tag,cosets_apply,inv_inv]
  rw [← he,← List.mem_toFinset]
  by_contra hn
  have h := Sift.strict_growth (cosets z.D) (QuotientGroup.mk 1) (asMembers T.S T.gens rfl)
    ((asMembers_generated _ _ _).ge (Subgroup.mem_top g⁻¹)) _ hn
  exact h.not_ge ((Finset.card_le_univ _).trans (Nat.card_eq_fintype_card.symm.le.trans z.size))

abbrev Point := Fin z.reps.length

def number : z.Tag ≃ z.Point :=
  let _ := z.equality
  {
    toFun x := ⟨_,by
      have h := List.idxOf_lt_length_of_mem (z.complete x)
      rwa [List.length_map] at h⟩
    invFun i := z.tag (z.reps.get i)
    left_inv x := by
      have h := List.getElem_idxOf (List.idxOf_lt_length_of_mem (z.complete x))
      rw [List.getElem_map] at h
      exact h
    right_inv i := by
      have hd : (z.reps.map z.tag).Nodup :=
        Sift.stages_nodup (cosets z.D) (QuotientGroup.mk 1) _ _
      have h := List.get_idxOf hd ⟨i.val,by rw [List.length_map]; exact i.isLt⟩
      rw [List.get_eq_getElem,List.getElem_map] at h
      exact Fin.ext h }

theorem degree : z.reps.length ≤ max 1 d * N.dimension :=
  ((Nat.card_fin _).symm.trans (Nat.card_congr z.number.symm)).le.trans z.size

def action : RightAction T.S z.Point where
  act i g := z.number ((cosets z.D).act (z.number.symm i) g)
  act_one i := by rw [RightAction.act_one,z.number.apply_symm_apply]
  act_mul i g h := by rw [z.number.symm_apply_apply,RightAction.act_mul]

def pos (g : T.S) := z.number (z.tag g)

theorem position (g h : T.S) : z.action.act (z.pos g) h = z.pos (g*h) := by
  change z.number ((cosets z.D).act (z.number.symm (z.number (z.tag g))) h) = _
  rw [z.number.symm_apply_apply,pos,tag,tag,RightAction.act_mul]

theorem onto : Function.Surjective z.pos :=
  fun i => ⟨_,z.number.apply_symm_apply i⟩

theorem belongs (g : T.S) : z.reps.get (z.pos g) * g⁻¹ ∈ z.D :=
  (cosets_iff _ _ _).mp (z.number.symm_apply_apply (z.tag g))

end Problem.Violation
end Restriction
end GI.Vector.Affine.Frame
