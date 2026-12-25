module

public import GIReduce.Abelian.Preliminary.Direct.Rows

@[expose] public section

/-!
# Correctness of the computed first test

Masking each kernel generator once per row is sufficient, even when
the chart does not split. Equality of the action kernels permits an
arbitrary faithful encoding of the action image.
-/

namespace GI.Abelian.Preliminary.Direct

open GI.Faithful Subgroup

variable {H G Q I P : Type*} [Group H] [Group G] [Group Q] [Group P]
    {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (π : G →* Q) (e : π.ker ≃* (∀ i, K i))
    (r : Request H) (θ : H →* Q) (L : Lifts θ r.left)
    (rows : List I) (cut : I → H → H) (b : I → I → Bool) (f : H →* P)

def matchingInput : GeneratorCoset P :=
  ⟨(generators r θ L rows cut).map f,1⟩

theorem matching_length : (matchingInput r θ L rows cut f).generators.length =
    r.first.length + rows.length * L.kernel.length := by
  rw [matchingInput,List.length_map,generators_length]

variable [Finite I] (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal]
    [∀ i, Finite (K i)] [(product π e E).Normal]
    (m : Moves π e) (h : ∀ i, Heavy.Accept (E i))
    (hc : Cuts q π e r θ L cut b) (hθ : θ = π.comp q)
    (hb : Identifies π e (r.left.map q) E b)
    (hf : Presents q f (joint π e E)) (hq : Function.Surjective q)
    (hr : ∀ i, i ∈ rows)

include hc hθ hb hf hq hr

theorem matching_generated :
    listGroup (matchingInput r θ L rows cut f).generators =
    ((expansion π e (r.left.map q) E m h).comap q).map f := by
  rw [matchingInput,listGroup_map]
  apply le_antisymm
  · exact map_mono (map_le_iff_le_comap.mp (generating_subset q π e r θ L rows cut b E m h
      hc hθ hb))
  let D := listGroup (generators r θ L rows cut)
  let T := (D.map f).comap f
  have hd : D ≤ T := fun _ hx => mem_map_of_mem f hx
  have hk : (joint π e E).ker ≤ T.map q := by
    intro g hg
    obtain ⟨x,rfl⟩ := hq g
    exact ⟨x,f.ker_le_comap _ (((presents_iff q f _).mp hf).ge hg),rfl⟩
  have ha : r.left.map q ≤ T.map q := by
    apply map_mono
    apply le_trans _ hd
    unfold D
    rw [Request.left,generators,listGroup_append]
    exact le_sup_left
  have hm : ∀ i, ∀ x ∈ L.kernel, q (cut i x) ∈ T.map q := by
    intro i x hx
    exact mem_map_of_mem q (hd (Subgroup.subset_closure (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i,hr i,List.mem_map_of_mem hx⟩))))
  have he := expansion_le π e (r.left.map q) E b hb m h _ ha hk
    (all_masks q π e r θ L cut b hc hθ _ hm)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hyx⟩ := he hx
  have hfx : f y = f x := (hf y x).mpr (congrArg _ hyx)
  rw [← hfx]
  exact hy

theorem matching_exact :
    (matchingInput r θ L rows cut f).solutions =
      f '' (q ⁻¹' (expansion π e (r.left.map q) E m h : Set G)) := by
  rw [GeneratorCoset.solutions,matching_generated q π e r θ L rows cut b f E m h hc hθ hb hf hq hr]
  ext x
  rw [mem_rightSet]
  change x * (1 : P)⁻¹ ∈ _ ↔ _
  rw [inv_one,mul_one]
  rfl

end GI.Abelian.Preliminary.Direct
