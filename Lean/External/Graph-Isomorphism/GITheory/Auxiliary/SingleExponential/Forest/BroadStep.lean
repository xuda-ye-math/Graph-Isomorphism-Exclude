module

public import GITheory.Auxiliary.SingleExponential.Forest.Outside

@[expose] public section

/-!
# Paying for the kernel of a wide class

All members have the same kernel on children. Its new top regions
inside any member fit under that member's former children. The binary
length deficit therefore pays the entire alternating order in one step.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest.Tree.Crown

open Equiv GI.Primitive

variable {X : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} (R : T.Crown H) (u : T.tops H)

def kernel := (R.project u).ker.map H.subtype

theorem kernel_le : R.kernel u ≤ H := Subgroup.map_subtype_le _

theorem idle_member (v : R.members u) : T.image (R.kernel u) v.val = ⊥ := by
  apply (T.quiet ((R.kernel_le u).trans R.valid)).mpr
  rintro _ ⟨g,hg,rfl⟩ _
  exact (R.in_ker (R.asTop u v) g).mp (R.agree u v ▸ hg)

theorem inside_children (v : R.members u) :
    Fits (inside (T.tops (R.kernel u)) v.val) (T.children v.val) := by
  intro w hw
  obtain ⟨hw,hle⟩ := Finset.mem_filter.mp hw
  have hn := (T.mem_active.mp (T.mem_tops.mp hw).1).2
  exact T.below (T.top_node hw) (lt_of_le_of_ne hle (fun h => hn (h.symm ▸ R.idle_member u v)))

theorem inside_width (v : R.members u) :
    (∑ w ∈ inside (T.tops (R.kernel u)) v.val, wide w.card) ≤
      (T.children u.val).card * wide (T.width v.val) := by
  have hs : Separate (inside (T.tops (R.kernel u)) v.val) :=
    (T.separate (R.kernel u)).subset (Finset.filter_subset _ _)
  refine ((R.inside_children u v).sum_wide (T.separate_children _) hs).trans ?_
  rw [← R.count u v,← smul_eq_mul,← Finset.sum_const]
  exact le_of_eq (Finset.sum_congr rfl fun _ hw =>
    congrArg wide (R.child_size (R.asTop u v) hw))

theorem kernel_index : (R.kernel u).relIndex H ≤
    2 ^ ((T.children u.val).card * height (T.children u.val).card) := by
  rw [kernel,Subgroup.relIndex,Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective,Subgroup.index_ker]
  refine (Subgroup.card_le_card_group _).trans ((Subgroup.card_le_card_group _).trans ?_)
  rw [Nat.card_perm,Nat.card_eq_fintype_card,Fintype.card_coe]
  exact wide_index _

theorem broad_step (hn : ¬R.Thin u) :
    T.Step H T (R.kernel u) ∧ T.bank (R.kernel u) < T.bank H := by
  have h := Refines.cut T (R.kernel_le u)
  have hl := (R.large u).1
  have hc := h.fits.wide_drop (T.separate H) (T.separate _) (R.member_top u)
    hl T.width (fun v hv => R.width_pos (R.asTop u ⟨v,hv⟩)) (fun v hv => R.size u ⟨v,hv⟩)
    (le_of_not_gt hn) (fun v hv => R.inside_width u ⟨v,hv⟩)
  have hh := h.local_mono
  have hi := h.support_mono
  have hp := Nat.mul_pos (show 0 < (T.children u.val).card by omega)
    (height_pos (T.children u.val).card)
  refine ⟨h.step (h.group.trans R.valid) (R.kernel_index u) ?_,?_⟩ <;>
    unfold bank broad <;> omega

end GI.Auxiliary.SingleExponential.Forest.Tree.Crown
