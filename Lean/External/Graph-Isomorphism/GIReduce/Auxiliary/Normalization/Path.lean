module

public import GIReduce.Auxiliary.Normalization.Witness
public import GIReduce.Auxiliary.Normalization.Packet
public import GITheory.Auxiliary.Normalization.Product
public import GITheory.Auxiliary.Normalization.Initial

@[expose] public section

/-!
# State for repeated restrictions

Representatives are kept in the original group. Each node describes
the right coset K z under consideration and a fresh short presentation
of K. Generators over the subgroup type are obtained just by retyping.
-/

namespace GI.Auxiliary.Normalization

open Equiv GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {f : Frame π s}

structure Data (π : G →* Perm X) where
  letters : Domain X
  inj : Function.Injective π

namespace Data

variable (D : Data π)

def test := Sift.fastMember (RightAction.ofPerm π) D.letters.points

theorem correct : MembershipSpec D.test :=
  Sift.fastMember_correct _ (by rw [RightAction.toPerm_ofPerm]; exact D.inj) _ D.letters.full

include D in
omit [DecidableEq G] [DecidableEq X] in
theorem order : Nat.card G ≤ (Fintype.card X).factorial := by
  simpa [Nat.card_perm,Nat.card_eq_fintype_card (α := X)] using
    Nat.card_le_card_of_injective π D.inj

include D in
omit [DecidableEq G] [DecidableEq X] in
theorem finite : Finite G := Finite.of_injective π D.inj

end Data

structure Path (π : G →* Perm X) (s : ℕ) [DecidableEq X] where
  frame : Frame π s
  gens : List G
  top : listGroup gens = frame.K
  short : 2^gens.length ≤ Nat.card G
  z : G

namespace Path

variable (D : Data π) (x : Path π s)

def make (f : Frame π s) (l : List G) (h : listGroup l = f.K) (z : G) : Path π s :=
  let : Finite G := D.finite
  ⟨f,compressWith D.test l,(listGroup_compressWith D.correct l).trans h,
    (compressWith_order D.correct l).trans (Subgroup.card_le_card_group _),z⟩

def localList : List x.frame.K :=
  x.gens.attach.map fun t =>
    ⟨t.val, x.top ▸ (show t.val ∈ listGroup x.gens from Subgroup.subset_closure t.property)⟩

omit [DecidableEq G] [Fintype X] in
theorem local_map : x.localList.map x.frame.K.subtype = x.gens := by
  rw [localList,List.map_map]
  exact (List.attach_map_val (l := x.gens) (f := id)).trans (List.map_id _)

omit [DecidableEq G] [Fintype X] in
theorem local_top : listGroup x.localList = ⊤ := by
  apply Subgroup.map_injective x.frame.K.subtype_injective
  rw [← listGroup_map, x.local_map,x.top,Subgroup.map_top,Subgroup.subtype_range]

def target (T : Set G) := T ∩ RightSet x.frame.K x.z

omit [DecidableEq G] [Fintype X] in
theorem closed {T : Set G} (ht : TernaryClosed T) : TernaryClosed (x.target T) :=
  fun _ _ _ g h k => ⟨ht g.1 h.1 k.1,rightSet_ternary _ _ g.2 h.2 k.2⟩

end Path

end GI.Auxiliary.Normalization
