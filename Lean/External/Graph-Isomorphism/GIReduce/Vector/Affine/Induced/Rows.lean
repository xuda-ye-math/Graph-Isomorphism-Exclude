module

public import GIReduce.Vector.Affine.Principal.ChainBounds

@[expose] public section
set_option Elab.async false
set_option backward.proofsInPublic true

/-!
# Numbering rows of an induced representation

The orbit is computed by membership testing in the embedded subgroup.
Each row has an explicit representative in the original group.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Restriction

open GI.Position.Batches GI.Faithful

variable [DecidableEq P] (C : N.Restriction)

abbrev Label := N.G ⧸ C.embed.range

def name (g : N.G) : C.Label := (cosets C.embed.range).act (QuotientGroup.mk 1) g

omit [DecidableEq P] in
theorem name_eq (g r : N.G) : C.name g = C.name r ↔ g*r⁻¹ ∈ C.embed.range :=
  cosets_iff _ _ _

def equality : DecidableEq C.Label :=
  cosetEq _ (Sift.fastMember N.π N.points (C.child.gens.map C.embed))
    (by
      intro g
      rw [Sift.fastMember_correct N.π N.faithful N.points N.full,listGroup_map,
        C.child.generated,Subgroup.map_top])

def reps : List N.G :=
  let _ := C.equality
  Sift.stages (cosets C.embed.range) (QuotientGroup.mk 1) N.gens N.dimension

theorem complete (x : C.Label) : x ∈ C.reps.map C.name := by
  let _ := C.equality
  let _ := Fintype.ofFinite C.Label
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  have he : C.name g⁻¹ = QuotientGroup.mk g := by rw [name,cosets_apply,inv_inv]
  rw [← he,← List.mem_toFinset]
  by_contra hn
  have h := Sift.strict_growth (cosets C.embed.range) (QuotientGroup.mk 1) N.gens
    (N.generated.ge (Subgroup.mem_top g⁻¹)) N.dimension hn
  exact h.not_ge ((Finset.card_le_univ _).trans (Nat.card_eq_fintype_card.symm.le.trans C.index_le))

abbrev Row := Fin C.reps.length

def number : C.Label ≃ C.Row :=
  let _ := C.equality
  {
    toFun x := ⟨_,by
      have h := List.idxOf_lt_length_of_mem (C.complete x)
      rwa [List.length_map] at h⟩
    invFun i := C.name (C.reps.get i)
    left_inv x := by
      have h := List.getElem_idxOf (List.idxOf_lt_length_of_mem (C.complete x))
      rw [List.getElem_map] at h
      exact h
    right_inv i := by
      have hd : (C.reps.map C.name).Nodup :=
        Sift.stages_nodup (cosets C.embed.range) (QuotientGroup.mk 1) N.gens N.dimension
      have h := List.get_idxOf hd ⟨i.val,by rw [List.length_map]; exact i.isLt⟩
      rw [List.get_eq_getElem,List.getElem_map] at h
      exact Fin.ext h }

theorem rows : C.reps.length = C.embed.range.index :=
  (Nat.card_fin _).symm.trans (Nat.card_congr C.number.symm)

theorem bound : C.reps.length ≤ N.dimension := C.rows.le.trans C.index_le

def outer : RightAction N.G C.Row where
  act i g := C.number ((cosets C.embed.range).act (C.number.symm i) g)
  act_one i := by rw [RightAction.act_one,C.number.apply_symm_apply]
  act_mul i g h := by rw [C.number.symm_apply_apply,RightAction.act_mul]

def rep (i : C.Row) := C.reps.get i

theorem rep_eq (i : C.Row) : C.name (C.rep i) = C.number.symm i := rfl

theorem move (i : C.Row) (g : N.G) :
    C.rep i * g * (C.rep (C.outer.act i g))⁻¹ ∈ C.embed.range := by
  rw [← C.name_eq,C.rep_eq]
  change C.name (C.rep i * g) =
    C.number.symm (C.number ((cosets C.embed.range).act (C.number.symm i) g))
  rw [C.number.symm_apply_apply,← C.rep_eq,name,name,RightAction.act_mul]

end Restriction
end GI.Vector.Affine.Frame
