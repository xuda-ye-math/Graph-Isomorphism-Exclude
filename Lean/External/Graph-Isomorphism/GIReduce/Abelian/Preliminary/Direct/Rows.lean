module

public import GITheory.Abelian.Preliminary.Direct.Mask
public import GIReduce.Abelian.Preliminary.Direct.Correct

@[expose] public section

/-!
# Constructing the enlarged list for linked matching

The kernel generators come from the existing top sifter. Each copy
of the list is masked to one projection-kernel class. The list may
repeat a class and has the exact displayed length for every cut.
-/

namespace GI.Abelian.Preliminary.Direct

open GI.Faithful Subgroup

variable {H G Q I P : Type*} [Group H] [Group G] [Group Q] [Group P]
    {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (π : G →* Q) (e : π.ker ≃* (∀ i, K i))
    (r : Request H) (θ : H →* Q) (L : Lifts θ r.left)

def generators (rows : List I) (cut : I → H → H) :=
  r.first ++ rows.flatMap (fun i => L.kernel.map (cut i))

theorem generators_length (rows : List I) (cut : I → H → H) :
    (generators r θ L rows cut).length = r.first.length + rows.length * L.kernel.length := by
  simp only [generators,List.length_append,List.length_flatMap,List.length_map]
  induction rows with
  | nil => simp
  | cons i t ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    omega

theorem kernel_onto (hθ : θ = π.comp q) :
    listGroup (L.kernel.map q) = (r.left.map q) ⊓ π.ker := by
  rw [listGroup_map,L.kernel_eq]
  ext g
  constructor
  · rintro ⟨x,⟨hx,hk⟩,rfl⟩
    exact ⟨⟨_,hx,rfl⟩,show q x ∈ π.ker by rwa [hθ] at hk⟩
  rintro ⟨⟨x,hx,rfl⟩,hk⟩
  exact ⟨x,⟨hx,by rw [hθ]; exact hk⟩,rfl⟩

variable (rows : List I) (cut : I → H → H) (b : I → I → Bool)

def Cuts : Prop := ∀ i, ∀ x ∈ L.kernel, ∃ y : π.ker,
    y.val = q x ∧ q (cut i x) = (mask π e b i y).val

theorem all_masks (hc : Cuts q π e r θ L cut b) (hθ : θ = π.comp q)
    (T : Subgroup G) (ht : ∀ i, ∀ x ∈ L.kernel, q (cut i x) ∈ T)
    (i : I) (x : π.ker) (hx : x.val ∈ r.left.map q) :
    (mask π e b i x).val ∈ T := by
  let D := (T.comap π.ker.subtype).comap (mask π e b i)
  have h : (r.left.map q) ⊓ π.ker ≤ D.map π.ker.subtype := by
    rw [← kernel_onto q π r θ L hθ]
    apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨y,hy,he⟩ := hc i a ha
    exact ⟨y,show (mask π e b i y).val ∈ T by rw [← he]; exact ht i a ha,hy⟩
  have hm : x.val ∈ D.map π.ker.subtype := h ⟨hx,x.property⟩
  obtain ⟨y,hy,he⟩ := hm
  rw [← show y = x from Subtype.ext he]
  exact hy

variable (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal] [∀ i, Finite (K i)]
    (m : Moves π e) (h : ∀ i, Heavy.Accept (E i))

theorem generating_subset (hc : Cuts q π e r θ L cut b) (hθ : θ = π.comp q)
    (hb : Identifies π e (r.left.map q) E b) :
    (listGroup (generators r θ L rows cut)).map q ≤ expansion π e (r.left.map q) E m h := by
  rw [map_le_iff_le_comap,generators,listGroup_append]
  refine sup_le (map_le_iff_le_comap.mp (le_expansion π e (r.left.map q) E m h)) ?_
  apply (Subgroup.closure_le _).mpr
  intro z hz
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,he⟩ := hc i x hx
  change q (cut i x) ∈ expanded π e (r.left.map q) E
  rw [he]
  apply (expanded_kernel π e _ _ _).mpr
  apply mask_source π e _ _ b hb
  rw [hy]
  exact ((kernel_onto q π r θ L hθ).le
    (Subgroup.subset_closure (List.mem_map_of_mem hx))).1

end GI.Abelian.Preliminary.Direct
