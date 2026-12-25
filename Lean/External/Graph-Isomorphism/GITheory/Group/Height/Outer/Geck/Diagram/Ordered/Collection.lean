module

public import GITheory.Group.Height.Outer.Geck.Diagram.Ordered.Product
public import GITheory.Group.Height.Outer.Geck.Diagram.Action.Orbits
public import GITheory.Group.Height.Outer.Geck.Diagram.Blocks

@[expose] public section

/-!
# Collecting a positive element into orbit blocks

The injective product on absolute root parameters and the injective
pivot map in the other direction imply bijectivity by finiteness.
Order the absolute roots with each diagram orbit contiguous.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    [Fintype ι] [P.IsReduced] {i j : ι} {g h x : Rep b K}

namespace Ordered

theorem exists_product [Finite K] (L : List ι) (hn : L.Nodup)
    (hm : ∀ i, i ∈ L ↔ b.IsPos i) (hg : g ∈ (splitDatum b K).U) :
    ∃ f : ι → K, product b L f = g := by
  let extend : ({i // b.IsPos i} → K) → ι → K :=
    fun f i => if h : b.IsPos i then f ⟨i,h⟩ else 0
  have hp := fun j => (hm j).mp
  let phi : ({i // b.IsPos i} → K) → (splitDatum b K).U :=
    fun f => ⟨product b L (extend f),product_mem b L hp _⟩
  have hi : Function.Injective phi := by
    intro f f' he
    have he' : product b L (extend f) = product b L (extend f') := congrArg Subtype.val he
    funext i
    have he'' := unique L hn hp he' i ((hm i).mpr i.property)
    simpa [extend,i.property] using he''
  obtain ⟨f,hf⟩ := Finite.surjective_of_injective ((upperMap_injective b K).comp hi)
    (upperMap b K ⟨g,hg⟩)
  exact ⟨extend f,congrArg Subtype.val (upperMap_injective b K hf)⟩

variable (D : Diagram b)

def blocks : List (Orb D) :=
  (Set.toFinite {O : Orb D | b.IsPos O.rep}).toFinset.toList

def roots : List ι := (blocks D).flatMap (fun O => O.val.toList)

omit [P.IsReduced] in
theorem mem_blocks (O : Orb D) : O ∈ blocks D ↔ b.IsPos O.rep :=
  Finset.mem_toList.trans (Set.Finite.mem_toFinset _)

omit [P.IsReduced] in
theorem nodup_blocks : (blocks D).Nodup := Finset.nodup_toList _

omit [P.IsReduced] in
theorem nodup_roots : (roots D).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun _ _ => Finset.nodup_toList _,(nodup_blocks D).imp ?_⟩
  intro O O' h i hi hi'
  exact h (((O.eq_iff i).mpr (Finset.mem_toList.mp hi)).symm.trans
    ((O'.eq_iff i).mpr (Finset.mem_toList.mp hi')))

theorem mem_roots (i : ι) : i ∈ roots D ↔ b.IsPos i := by
  simp only [roots,List.mem_flatMap,Finset.mem_toList,mem_blocks,← Orb.eq_iff]
  rw [← orb_pos_rep D i]
  exact ⟨by rintro ⟨O,hO,he⟩; rwa [he],fun he => ⟨_,he,rfl⟩⟩

omit [P.IsReduced] in
theorem product_mem_subgroup (A : Subgroup (Rep b K)) (L : List (Orb D)) (f : Orb D → Rep b K)
    (h : ∀ O ∈ L, f O ∈ A) : (L.map f).prod ∈ A := by
  apply A.list_prod_mem
  intro g hg
  obtain ⟨O,hO,rfl⟩ := List.mem_map.mp hg
  exact h O hO

def part (f : ι → K) (O : Orb D) : Rep b K := product b O.val.toList f

theorem part_mem (f : ι → K) (O : Orb D) : part D f O ∈ orbitBlock D K O := by
  apply (orbitBlock D K O).list_prod_mem
  intro g hg
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  exact root_le_orbitBlock D K O (Finset.mem_toList.mp hi) ⟨f i,rfl⟩

theorem parts (f : ι → K) :
    ((blocks D).map (part D f)).prod = product b (roots D) f := by
  unfold roots
  generalize blocks D = L
  induction L with
  | nil => simp [product]
  | cons O L ih =>
    rw [List.map_cons,List.prod_cons,ih,List.flatMap_cons]
    simp only [product,part,List.map_append,List.prod_append]

theorem exists_parts [Finite K] (hg : g ∈ (splitDatum b K).U) :
    ∃ f : Orb D → Rep b K, (∀ O, f O ∈ orbitBlock D K O) ∧ ((blocks D).map f).prod = g := by
  obtain ⟨f,hf⟩ := exists_product _ (nodup_roots D) (mem_roots D) hg
  exact ⟨part D f,part_mem D f,(parts D f).trans hf⟩

end Ordered
end GI.Geck.Bruhat
end
