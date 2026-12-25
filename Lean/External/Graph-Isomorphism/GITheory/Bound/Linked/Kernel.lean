module

public import GITheory.Bound.Linked.Support

@[expose] public section

/-!
# The full homogeneous kernel from local source groups

Lift the action of a kernel element independently onto each row.
Their product agrees with it on every active point. The remaining
element fixes all active points and is accounted for explicitly.
-/

namespace GI.Faithful.Linked

variable {G Q I X C : Type*} [Group G] [Group Q]

theorem flat_group (l : List I) (hc : ∀ i, i ∈ l) (s : I → List G) :
    listGroup (l.flatMap s) = ⨆ i, listGroup (s i) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
    exact (le_iSup (fun j => listGroup (s j)) i) (Subgroup.subset_closure hi)
  apply iSup_le
  intro i
  apply (Subgroup.closure_le _).mpr
  exact fun g hg => Subgroup.subset_closure (List.mem_flatMap.mpr ⟨i,hc i,hg⟩)

namespace System

variable (S : System G Q I X) (a : X → C) (l : List I) (hl : l.Nodup) (hc : ∀ i, i ∈ l)

private theorem prod_mem (K : Subgroup G) (f : I → G) (hf : ∀ i, f i ∈ K) :
    (l.map f).prod ∈ K := by
  induction l with
  | nil => exact K.one_mem
  | cons i l ih => exact K.mul_mem (hf i) ih

include hl hc in
theorem source_kernel (hi : S.Independent) :
    S.source a ⊓ S.top.ker = S.invisible ⊔ ⨆ i, S.localSource a i ⊓ S.supported i := by
  refine le_antisymm ?_ (sup_le (S.invisible_le a) (iSup_le (S.supported_le a)))
  intro g hg
  choose f hf he using fun i => hi i g hg.2
  let K := ⨆ i, S.localSource a i ⊓ S.supported i
  have hfK (i : I) : f i ∈ K := by
    apply le_iSup (fun j => S.localSource a j ⊓ S.supported j) i
    refine ⟨⟨by rw [(hf i).1,S.rows.act_one],?_⟩,hf i⟩
    intro x hx
    rw [← he i x hx]
    exact hg.1 i _ hx
  let u := (l.map f).prod
  have hu : u ∈ K := prod_mem l K f hfK
  have hv : g * u⁻¹ ∈ S.invisible := by
    refine ⟨?_,?_⟩
    · rw [map_mul,map_inv,show S.top g = 1 from hg.2,
        show S.top u = 1 from S.combine_top f hf l,inv_one,one_mul]
    rintro x ⟨i,hx⟩
    have heq : S.points.act x g = S.points.act x u :=
      (he i _ hx).trans (S.combine_inside f hf l hl (hc i) hx).symm
    rw [S.points.act_mul,heq,S.points.act_inv]
  rw [← inv_mul_cancel_right g u]
  exact (S.invisible ⊔ K).mul_mem ((show S.invisible ≤ S.invisible ⊔ K from le_sup_left) hv)
    ((show K ≤ S.invisible ⊔ K from le_sup_right) hu)

include hl hc in
theorem kernel_list (hi : S.Independent) (t : List G) (ht : listGroup t = S.invisible)
    (s : I → List G) (hs : ∀ i, listGroup (s i) = S.localSource a i ⊓ S.supported i) :
    listGroup (t ++ l.flatMap s) = S.source a ⊓ S.top.ker := by
  rw [listGroup_append,ht,flat_group _ hc,S.source_kernel a l hl hc hi]
  simp only [hs]

end System
end GI.Faithful.Linked
