module

public import GITheory.Auxiliary.SingleExponential.Forest.Narrow

@[expose] public section

/-!
# The top actions of a reduced tree

Each first active vertex is fixed by the whole group. The permutation
of its children gives a surjection onto a large alternating group.
Every child has the same number of leaves.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv GI.Position.Batches.Mixed

variable {X : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} {v : Finset X}

structure Crown (T : Tree X) (H : Subgroup (Perm X)) : Prop where
  valid : H ≤ T.aut
  reduced : T.Reduced H

def width (T : Tree X) (v : Finset X) := v.card / (T.children v).card

namespace Crown

variable (R : T.Crown H) (u : T.tops H)

include R in
theorem large : T.LargeAt H u.val := R.reduced.large (T.mem_tops.mp u.property).1

include R in
theorem many : 1024 ≤ Nat.card (T.children u.val) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (R.large u).1

def enter : H →* T.stab H u.val := (MonoidHom.id H).codRestrict _
  (fun g => (T.stab_iff R.valid).mpr (T.top_fixed R.valid u.property g.val g.property))

def project : H →* alternatingGroup (T.children u.val) :=
  (MulEquiv.subgroupCongr (R.large u).2).toMonoidHom.comp
    ((T.atVertex H u.val).comp (R.enter u))

theorem project_onto : Function.Surjective (R.project u) :=
  (MulEquiv.subgroupCongr (R.large u).2).surjective.comp
    ((T.atVertex_onto H u.val).comp (fun g => ⟨g.val,Subtype.ext rfl⟩))

theorem project_apply (g : H) (i : T.children u.val) :
    (((R.project u g).val i).val) = regions X g.val i.val := rfl

theorem in_ker (g : H) :
    g ∈ (R.project u).ker ↔ ∀ v ∈ T.children u.val, Stable g.val v := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun he v hv => move_eq.mp
    (congrArg (fun f : alternatingGroup (T.children u.val) => (f.val ⟨v,hv⟩).val) he),
    fun h => Subtype.ext (Perm.ext fun i => Subtype.ext (move_eq.mpr (h _ i.property)))⟩

include R in
theorem uniform {w : Finset X} (hv : v ∈ T.children u.val) (hw : w ∈ T.children u.val) :
    v.card = w.card := by
  have := R.many u
  obtain ⟨a,he⟩ := alternating_transitive (by omega : 4 ≤ Nat.card (T.children u.val))
    ⟨v,hv⟩ ⟨w,hw⟩
  obtain ⟨g,rfl⟩ := R.project_onto u a
  exact (move_card g.val v).symm.trans (congrArg (fun i : T.children u.val => i.val.card) he)

include R in
theorem volume_of_child (hv : v ∈ T.children u.val) :
    u.val.card = (T.children u.val).card * v.card := by
  rw [← T.sum_children (T.active_large (T.mem_tops.mp u.property).1)]
  simpa only [Finset.sum_const,smul_eq_mul] using
    Finset.sum_congr (s₁ := T.children u.val) (s₂ := T.children u.val) rfl
      (show ∀ w ∈ T.children u.val, w.card = v.card from fun _ hw => R.uniform u hw hv)

include R in
theorem child_size (hv : v ∈ T.children u.val) : v.card = T.width u.val := by
  have := (R.large u).1
  rw [width,R.volume_of_child u hv,Nat.mul_div_cancel_left _ (by omega)]

include R in
theorem width_pos : 0 < T.width u.val := by
  have := (R.large u).1
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < (T.children u.val).card)
  rw [← R.child_size u hv]
  exact Finset.card_pos.mpr (T.inhabited _ (T.child.mp hv).1)

include R in
theorem volume : u.val.card = (T.children u.val).card * T.width u.val := by
  have := (R.large u).1
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < (T.children u.val).card)
  exact (R.volume_of_child u hv).trans (congrArg (_ * ·) (R.child_size u hv))

end Crown
end GI.Auxiliary.SingleExponential.Forest.Tree
