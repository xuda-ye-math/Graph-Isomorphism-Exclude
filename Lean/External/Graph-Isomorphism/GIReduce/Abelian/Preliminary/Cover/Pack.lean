module

public import GIReduce.Abelian.Preliminary.Cover.Chart

@[expose] public section

/-!
# Assembling product denominator lists

Clip the generators of each local inverse image to that coordinate
and append the original chart denominator. The resulting list
generates the full inverse image of the coordinate product.
-/

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Service GI.Faithful Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q] [DecidableEq I]
    {n : ℕ} (C : Chart H Q I n) (l : I → List C.top.ker)

def part (i : I) := (l i).map (fun x => C.clip (Direct.singleton i) x.val)

def combine := C.invisible ++ C.rows.flatMap (C.part l)

theorem combine_length :
    (C.combine l).length = C.invisible.length + (C.rows.map (fun i => (l i).length)).sum := by
  simp only [combine,List.length_append,List.length_flatMap,part,List.length_map]

variable {G : Type*} [Group G] {K : I → Type} [∀ i, Group (K i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    {C l} (h : C.Valid q π e) (E : ∀ i, Subgroup (K i))
    (hl : ∀ i, listGroup (l i) = (E i).comap (h.entry i))
include hl

theorem Valid.part_image (i : I) :
    (listGroup (C.part l i)).map q = (E i).map (h.inclusion i) := by
  rw [← listGroup_map,part,List.map_map]
  have he : (q : H → G) ∘ (fun x : C.top.ker => C.clip (Direct.singleton i) x.val) =
      ⇑((h.inclusion i).comp (h.entry i)) := funext (h.clip_entry i)
  rw [he,listGroup_map,← map_map,hl,map_comap_eq_self_of_surjective (h.entry_onto i)]

theorem Valid.product_upper :
    (listGroup (C.combine l)).map q ≤ product π e E := by
  rw [combine,listGroup_append,Subgroup.map_sup,h.denominator,show q.ker.map q = ⊥ from (Subgroup.map_eq_bot_iff _).mpr le_rfl,bot_sup_eq]
  apply map_le_iff_le_comap.mpr
  apply (Subgroup.closure_le _).mpr
  intro x hx
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
  have he := (h.part_image E hl i).le (mem_map_of_mem q (Subgroup.subset_closure hi))
  obtain ⟨y,hy,he⟩ := he
  change q x ∈ product π e E
  rw [← he]
  refine (product_iff π e E (e.symm (Pi.mulSingle i y))).mpr ?_
  intro j
  rw [e.apply_symm_apply]
  by_cases hji : j = i
  · subst j; rwa [Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne hji]
  exact one_mem _

variable [Finite I]

theorem Valid.product_lower :
    product π e E ≤ (listGroup (C.combine l)).map q := by
  let t := π.ker.subtype.comp e.symm.toMonoidHom
  have he : Subgroup.pi Set.univ E ≤ ((listGroup (C.combine l)).map q).comap t := by
    rw [pi_le_iff]
    intro i
    rw [← map_le_iff_le_comap,map_map]
    change (E i).map (h.inclusion i) ≤ _
    rw [← h.part_image E hl i]
    apply map_mono
    apply Subgroup.closure_mono
    exact fun _ hx => List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,C.complete i,hx⟩)
  intro g hg
  obtain ⟨x,rfl,hx⟩ := (product_mem π e E).mp hg
  have hx' : t (e x) ∈ (listGroup (C.combine l)).map q :=
    he ((mem_pi _).mpr (fun i _ => hx i))
  change (e.symm (e x)).val ∈ _ at hx'
  rwa [e.symm_apply_apply] at hx'

theorem Valid.combine_eq : listGroup (C.combine l) = (product π e E).comap q := by
  have he := le_antisymm (h.product_upper E hl) (h.product_lower E hl)
  have hk : q.ker ≤ listGroup (C.combine l) := by
    rw [← h.denominator,combine,listGroup_append]
    exact le_sup_left
  rw [← he,comap_map_eq_self hk]

end GI.Abelian.Preliminary.Cover.Chart
