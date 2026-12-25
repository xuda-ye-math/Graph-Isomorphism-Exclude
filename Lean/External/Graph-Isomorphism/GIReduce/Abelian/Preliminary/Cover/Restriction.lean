module

public import GIReduce.Abelian.Preliminary.Cover.Graph
public import GITheory.Group.Services.Search.Domain

@[expose] public section

/-!
# Restricted action kernels without an action representation

A list map into the chart need only agree with the desired
homomorphism modulo the denominator. The lifted graph is sifted
on the chart domains, and its first coordinates give the restricted
kernel. Kernel equality is tested on generators in both directions.
-/

namespace GI.Abelian.Preliminary.Cover

open GI.Faithful GI.Service GI.Faithful.Linked.Presented.Side Subgroup

variable {D H : Type} [Group D] [Group H] {P : Type*} [Group P]
    (s : List D) (N : List H) (a : D → H)

def lifted := s.map (fun x => (x,a x)) ++ productGenerators ([] : List D) N

theorem lifted_length : (lifted s N a).length = s.length + N.length := by
  simp [lifted,productGenerators]

variable (f : H →* P) (ρ : D →* P) (ha : ∀ x ∈ s, f (a x) = ρ x)
    (hN : listGroup N = f.ker)
include ha hN

theorem lifted_exact : listGroup (lifted s N a) =
    (listGroup s).prod ⊤ ⊓ equalPairs ρ f := by
  rw [lifted,listGroup_append,listGroup_product,hN,
    show listGroup ([] : List D) = ⊥ by simp [listGroup]]
  let A := listGroup (s.map (fun x => (x,a x)))
  let B := (listGroup s).prod ⊤ ⊓ equalPairs ρ f
  have h : A ≤ B := by
    apply (Subgroup.closure_le _).mpr
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact ⟨⟨subset_closure hx,mem_top _⟩,(ha _ hx).symm⟩
  have him : A.map (MonoidHom.fst D H) = B.map (MonoidHom.fst D H) := by
    refine le_antisymm (map_mono h) ?_
    change B.map _ ≤ (listGroup _).map _
    rw [← listGroup_map,List.map_map]
    change B.map _ ≤ listGroup (s.map id)
    rw [List.map_id]
    rintro _ ⟨p,hp,rfl⟩
    exact hp.1.1
  have hk : B ⊓ (MonoidHom.fst D H).ker = (⊥ : Subgroup D).prod f.ker := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨_,he⟩,hx⟩
      have h : x = 1 := hx
      exact ⟨h,(show f y = ρ x from he.symm).trans (by rw [h,map_one])⟩
    rintro ⟨hx,hy⟩
    have h : x = 1 := hx
    subst x
    exact ⟨⟨⟨one_mem _,mem_top _⟩,(map_one ρ).trans (MonoidHom.mem_ker.mp hy).symm⟩,rfl⟩
  exact hk ▸ generated_by_image_kernel _ h him

variable {m n : ℕ} (u : D →* Perm m) (v : H →* Perm n)
    (hu : Function.Injective u) (hv : Function.Injective v)

def restriction :=
  (Lifts.kernelList (productAction u v) v (MonoidHom.snd D H) (lifted s N a)).map
    (MonoidHom.fst D H)

include hu hv in
theorem restriction_exact :
    listGroup (restriction s N a u v) = listGroup s ⊓ ρ.ker := by
  rw [restriction,listGroup_map,Lifts.kernelList_spec _ _
    (productAction_injective u v hu hv) hv,lifted_exact s N a f ρ ha hN]
  ext x
  constructor
  · rintro ⟨p,⟨⟨hp,he⟩,hk⟩,rfl⟩
    have hy : p.2 = 1 := hk
    exact ⟨hp.1,(show ρ p.1 = f p.2 from he).trans (by rw [hy,map_one])⟩
  rintro ⟨hx,hk⟩
  exact ⟨(x,1),⟨⟨⟨hx,mem_top _⟩,(MonoidHom.mem_ker.mp hk).trans (map_one f).symm⟩,rfl⟩,rfl⟩

omit ha hN in
theorem restriction_length (hu : Function.Injective u) (hv : Function.Injective v) :
    (restriction s N a u v).length ≤ s.length + N.length + (n+(m+n))*((m+n)+n) := by
  rw [restriction,List.length_map]
  refine (Lifts.kernelList_length (productAction u v) v
    (productAction_injective u v hu hv) (MonoidHom.snd D H) (lifted s N a)).trans ?_
  rw [lifted_length]

end GI.Abelian.Preliminary.Cover
