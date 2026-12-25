module

public import GIReduce.Abelian.Preliminary.Direct.Rows
public import GITheory.Abelian.Preliminary.Direct.Clip

@[expose] public section

/-!
# Computing the kernel classes from action maps

Only restricted kernel lists and evaluations of the action maps are
needed. Testing both inclusions detects equality of the projection
kernels on the denoted source, also for nonfaithful charts.
-/

namespace GI.Abelian.Preliminary.Direct

open GI.Faithful Subgroup

variable {H D G Q I : Type*} [Group H] [Group D] [Group G] [Group Q]
    {K : I → Type} [∀ i, Group (K i)] {P : I → Type*} [∀ i, Group (P i)]
    [∀ i, DecidableEq (P i)] (s : List D)
    (ρ : ∀ i, D →* P i) (L : ∀ i, Lifts (ρ i) (listGroup s))

def below (i j : I) := (L i).kernel.all (fun x => decide (ρ j x = 1))

theorem below_iff (i j : I) :
    below s ρ L i j = true ↔ listGroup s ⊓ (ρ i).ker ≤ (ρ j).ker := by
  rw [below,List.all_eq_true,← (L i).kernel_eq]
  unfold listGroup
  rw [Subgroup.closure_le]
  simp only [decide_eq_true_eq,Set.subset_def,Set.mem_ofPred_eq,SetLike.mem_coe,
    MonoidHom.mem_ker]

def detects (i j : I) := below s ρ L i j && below s ρ L j i

variable (π : G →* Q) (e : π.ker ≃* (∀ i, K i)) (A : Subgroup G)
    (E : ∀ i, Subgroup (K i)) [∀ i, (E i).Normal]
    (u : D →* π.ker)

def Reads := ∀ i x, ρ i x = 1 ↔ e (u x) i ∈ centralizer (E i : Set (K i))

variable (hu : (listGroup s).map u = source π A) (hρ : Reads ρ π e E u)
include hu hρ

theorem below_blocks (i j : I) :
    below s ρ L i j = true ↔
      blocks E (coordinate π e A) i ≤ blocks E (coordinate π e A) j := by
  rw [below_iff]
  constructor
  · intro h x hx
    obtain ⟨d,hd,he⟩ := hu.ge x.property
    rw [block_iff,← he,← hρ] at hx ⊢
    exact h ⟨hd,hx⟩
  rintro h d ⟨hd,hk⟩
  let x : source π A := ⟨u d,hu.le (mem_map_of_mem _ hd)⟩
  exact (hρ j d).mpr ((block_iff π e A E j x).mp (h
    ((block_iff π e A E i x).mpr ((hρ i d).mp hk))))

theorem identifies : Identifies π e A E (detects s ρ L) := by
  intro i j
  rw [detects,Bool.and_eq_true,below_blocks s ρ L π e A E u hu hρ,
    below_blocks s ρ L π e A E u hu hρ,and_comm,le_antisymm_iff]

omit hu hρ in
theorem cuts (q : H →* G) (r : Request H) (θ : H →* Q) (M : Lifts θ r.left)
    (hθ : θ = π.comp q) (clip : (I → Bool) → H → H) (h : Clips q π e clip)
    (b : I → I → Bool) :
    Cuts q π e r θ M (fun i => clip (b i)) b := by
  intro i x hx
  have hp : π (q x) = 1 := by
    have hh : x ∈ r.left ⊓ θ.ker :=
      M.kernel_eq.le (Subgroup.subset_closure hx)
    rw [hθ] at hh
    exact hh.2
  obtain ⟨y,hy,he⟩ := h (b i) x hp
  refine ⟨⟨q x,hp⟩,rfl,hy.symm.trans (congrArg Subtype.val (e.injective ?_))⟩
  exact funext fun j => (he j).trans (mask_apply π e b i j _).symm

end GI.Abelian.Preliminary.Direct
