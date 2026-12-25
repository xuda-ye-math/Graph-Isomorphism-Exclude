module

public import GITheory.Auxiliary.SingleExponential.Central.Cut

@[expose] public section

/-!
# Lifting a cut from an independent domain

Pull the cut subgroup back from the action on one domain. Its relative
index is unchanged. The cut remains independent after adjoining any
completed independent domains outside this one.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Cut

open Equiv GI.Position.Batches.Mixed Forest

variable {X : Type} [DecidableEq X] {A B D : Finset X} {H K : Subgroup (Perm X)}

variable (h : Independent H B)

def action : H →* Perm B := restrictPerm H.subtype B fun g => h.fixed _ g.property

variable (C : Finset B)

def inside := ((group (action h).range C).comap (action h)).map H.subtype

theorem inside_le : inside h C ≤ H := Subgroup.map_subtype_le _

theorem index : (inside h C).relIndex H = (group (action h).range C).relIndex (action h).range := by
  unfold Subgroup.relIndex Subgroup.subgroupOf inside
  rw [Subgroup.comap_map_eq_self_of_injective H.subtype_injective,Subgroup.index_comap]
  rfl

def expand (C : Finset B) : Finset X := C.image Subtype.val

theorem expand_le : expand C ⊆ B := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
  exact y.property

theorem coe_mem (x : B) : x.val ∈ expand C ↔ x ∈ C :=
  by simp [expand]

theorem image_stable {g : H} (hg : Stable (action h g) C) :
    Stable g.val (expand C) := by
  intro x
  by_cases hx : x ∈ B
  · exact (coe_mem C (action h g ⟨x,hx⟩)).trans ((hg ⟨x,hx⟩).trans
      (coe_mem C ⟨x,hx⟩).symm)
  have nh : g.val x ∉ B := mt (h.fixed _ g.property x).mp hx
  exact iff_of_false (mt (fun hx => expand_le C hx) nh) (mt (fun hx => expand_le C hx) hx)

theorem image_independent : Independent (inside h C) (expand C) := by
  have hf : Tree.Fixed (inside h C) (expand C) := by
    rintro _ ⟨g,hg,rfl⟩
    exact image_stable h C (independent.fixed (action h g) hg)
  refine ⟨hf,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  let u := mask (action h g) C (independent.fixed (action h g) hg)
  have hu : u ∈ group (action h).range C := independent.restrict _ hg
  obtain ⟨a,ha⟩ := le hu
  let k : H := ⟨_,h.restrict _ a.property⟩
  have hk : action h k = u := by
    rw [← ha]
    exact Perm.ext fun x => Subtype.ext (mask_in (h.fixed _ a.property) x.property)
  refine ⟨k,show action h k ∈ group (action h).range C from hk.symm ▸ hu,?_⟩
  ext x
  by_cases hx : x ∈ B
  · have he : k.val x = (u ⟨x,hx⟩).val :=
      congrArg (fun p : Perm B => (p ⟨x,hx⟩).val) hk
    change k.val x = _
    rw [he]
    by_cases hxc : x ∈ expand C
    · rw [mask_in _ hxc]
      exact congrArg Subtype.val (mask_in (independent.fixed (action h g) hg)
        ((coe_mem C ⟨x,hx⟩).mp hxc))
    rw [mask_out _ hxc]
    exact congrArg Subtype.val (mask_out (independent.fixed (action h g) hg)
      (mt (coe_mem C ⟨x,hx⟩).mpr hxc))
  rw [mask_out _ (mt (fun hx => expand_le C hx) hx)]
  exact mask_out (h.fixed _ a.property) hx

theorem disjoint_independent (hd : Independent H D) (he : Disjoint D B) :
    Independent (inside h C) D := by
  refine ⟨fun g hg => hd.fixed g (inside_le h C hg),?_⟩
  intro g hg
  let k : H := ⟨_,hd.restrict g (inside_le h C hg)⟩
  have hk : action h k = 1 :=
    Perm.ext fun x => Subtype.ext (mask_out (hd.fixed g (inside_le h C hg))
      (Finset.disjoint_right.mp he x.property))
  exact ⟨k,show action h k ∈ group (action h).range C by rw [hk]; exact Subgroup.one_mem _,rfl⟩

variable [Fintype X]

theorem lift_good (hd : Independent H D) (he : Disjoint D B) (hk : H ≤ K)
    (hw : H.relIndex K ≤ 2 ^ (242 * Fintype.card X))
    (hb : 2 * B.card ≤ Fintype.card X) (hc : Good (action h).range C) :
    Good K (D ∪ expand C) := by
  apply good_of ((inside_le h C).trans hk) ((disjoint_independent h C hd he).union
    (image_independent h C) (he.mono_right (expand_le C)))
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ (inside_le h C) hk,index]
  refine (Nat.mul_le_mul hc hw).trans ?_
  rw [← pow_add,Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end GI.Auxiliary.SingleExponential.Central.Cut
