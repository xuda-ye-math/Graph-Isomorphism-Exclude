module

public import GITheory.Bound.Cyclic.Local
public import GITheory.Group.Maps.Compute

@[expose] public section

/-!
# Computing a lift inside one input subgroup

Let f be a quotient whose kernel generators are given. Restrict its
source to one input subgroup A. On two copies of the same permutation
domain, use the pairs (a,a) for generators of A and (1,k) for the
kernel generators. This recovers a lift in A of each given *ambient*
representative of a quotient element, as well as generators of the
restricted kernel. No enumeration of the quotient occurs.
-/

namespace GI.Faithful.Adjust

variable {G H X : Type} [Group G] [Group H] (f : G →* H) (ker : List G)
    (hk : listGroup ker = f.ker) (s : List G)

def paired : List (listGroup s × G) :=
  (Service.fullList (listGroup s) s rfl).map (fun x => (x,x.val)) ++
    productGenerators [] ker

theorem paired_length : (paired ker s).length = s.length + ker.length := by
  simp [paired,Service.fullList,Service.liftList,productGenerators]

include hk in
theorem paired_exact :
    listGroup (paired ker s) = equalPairs (f.comp (listGroup s).subtype) f := by
  rw [paired,listGroup_append,listGroup_product,hk]
  have h (Y : Type) [Group Y] : listGroup ([] : List Y) = ⊥ := by simp [listGroup]
  rw [h]
  apply equalPairs_generated _ _ _ _ bot_le
  · intro p hp
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    rfl
  rw [List.map_map]
  change listGroup ((Service.fullList _ s rfl).map id) = _
  rw [List.map_id,Service.fullList_eq]

variable (ρ : RightAction G X) (xs : List X) (hρ : Function.Injective ρ.toPerm)
    (hx : ∀ x, x ∈ xs)

include hρ in
theorem injective : Function.Injective (ρ.comap (listGroup s).subtype).toPerm := by
  intro a b h
  apply Subtype.ext
  apply ρ.eq_of_act_eq hρ
  intro x
  have he := congrArg (fun p : Equiv.Perm X => p⁻¹ x) h
  rw [RightAction.inv_toPerm_apply,RightAction.inv_toPerm_apply] at he
  exact he

variable [Fintype X] [DecidableEq X]

def pick (y : G) : G :=
  (GI.Paired.lift (ρ.comap (listGroup s).subtype) ρ xs xs (paired ker s) y).val

theorem inside (y : G) : pick ker s ρ xs y ∈ listGroup s :=
  (GI.Paired.lift (ρ.comap (listGroup s).subtype) ρ xs xs (paired ker s) y).property

def kernel : List G :=
  (GI.Paired.kernelList (ρ.comap (listGroup s).subtype) ρ xs xs (paired ker s)).map
    (listGroup s).subtype

include hx hρ in
theorem kernel_length :
    (kernel ker s ρ xs).length ≤ s.length + ker.length +
      (xs.length + xs.length) * (Fintype.card X + Fintype.card X) := by
  rw [kernel,List.length_map,← paired_length]
  exact GI.Paired.kernelList_length _ _ _ _ hx hx (injective s ρ hρ) hρ _

include hk hx hρ

theorem pick_correct (y : G) (hy : f y ∈ (listGroup s).map f) :
    f (pick ker s ρ xs y) = f y := by
  apply GI.Paired.lift_correct _ _ _ _ hx hx (injective s ρ hρ) hρ _
    (paired_exact f ker hk s)
  obtain ⟨x,hx,he⟩ := hy
  exact ⟨⟨x,hx⟩,he⟩

theorem kernel_correct : listGroup (kernel ker s ρ xs) = listGroup s ⊓ f.ker := by
  rw [kernel,listGroup_map,GI.Paired.kernelList_correct _ _ _ _ hx hx (injective s ρ hρ) hρ _
    (paired_exact f ker hk s)]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩
  intro h
  exact ⟨⟨y,h.1⟩,h.2,rfl⟩

end GI.Faithful.Adjust
