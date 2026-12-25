module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Basic
public import GIReduce.Table.Listed.Conjunction

@[expose] public section

/-!
# Intersections of complete fibers

A projected answer becomes an ordinary answer when both operands
contain the kernel. This applies to one-block requests with complete
operands. Completeness passes through an intersection, including when
the result is empty.
-/

namespace GI.Vector.Homogeneous.Terminal

open GI.Faithful GI.Tables

variable {G L : Type} [Group G] [Group L] {k s : ℕ} {μ : G →* L}

theorem preimage_full (μ : G →* L) (a : GeneratorCoset G)
    (h : μ.ker ≤ listGroup a.generators) :
    μ ⁻¹' (a.project μ).solutions = a.solutions := by
  rw [GeneratorCoset.solutions,GeneratorCoset.project,listGroup_map,lift_coset,
    Subgroup.comap_map_eq,sup_eq_left.mpr h]
  rfl

theorem Projected.good {w : Tables.Question k G} {z : w.Reply}
    (hz : Projected s μ w z) (hf : Full μ w) : w.Good s z := by
  refine ⟨?_,hz.2⟩
  rw [hz.1,Set.preimage_inter,preimage_full _ _ hf.1,preimage_full _ _ hf.2]

theorem pair_contains (hk : 1 ≤ k) (a b z : GeneratorCoset G)
    (hz : μ.ker ≤ listGroup z.generators) :
    (projection μ (Pair.request hk a b).overBase).ker ≤
      listGroup ((z.project (Pair.embed G)).project
        (Pair.request hk a b).includeBase).generators := by
  let W := Pair.request hk a b
  change _ ≤ listGroup ((z.generators.map (Pair.embed G)).map W.includeBase)
  erw [listGroup_map W.includeBase,listGroup_map (Pair.embed G)]
  intro x hx
  obtain ⟨hb,ho⟩ := (Wreath.map_kernel _ _).mp hx
  let i₀ : Fin 1 := 0
  have h : (x.base i₀).1 ∈ μ.ker := MonoidHom.mem_ker.mpr (congrArg Prod.fst (hb i₀))
  refine ⟨Pair.embed G (x.base i₀).1,⟨_,hz h,rfl⟩,?_⟩
  refine Wreath.ext ?_ ho.symm
  funext i
  rw [Subsingleton.elim (α := Fin 1) i i₀]
  exact Prod.ext rfl (congrArg (@Prod.snd L (noExtra k).group) (hb i₀)).symm

theorem pair_full (hk : 1 ≤ k) (a b : GeneratorCoset G)
    (ha : μ.ker ≤ listGroup a.generators) (hb : μ.ker ≤ listGroup b.generators) :
    Full μ (Pair.request hk a b).overBase :=
  ⟨pair_contains hk a b a ha,pair_contains hk a b b hb⟩

def Stable (J : Subgroup G) (U : Set G) : Prop :=
  ∀ ⦃g h : G⦄, g ∈ U → h ∈ J → h * g ∈ U

theorem stable_iff (J : Subgroup G) (a : Answer G) :
    Stable J (GeneratorCoset.interpret a).solutions ↔
    ∀ b, a = some b → J ≤ listGroup b.generators := by
  cases a with
  | none =>
    exact iff_of_true (fun _ _ h => False.elim h) (fun _ h => by contradiction)
  | some b =>
    change Stable J (RightSet (listGroup b.generators) b.rep) ↔ _
    constructor
    · intro h c hc
      cases Option.some.inj hc
      intro x hx
      have hr : b.rep ∈ RightSet (listGroup b.generators) b.rep := by
        rw [mem_rightSet,mul_inv_cancel]
        exact Subgroup.one_mem _
      have he := h hr hx
      rwa [mem_rightSet,mul_inv_cancel_right] at he
    · intro h g x hg hx
      rw [mem_rightSet] at hg ⊢
      rw [mul_assoc]
      exact Subgroup.mul_mem _ (h b rfl hx) hg

theorem stable_all (J : Subgroup G) {l : List (Answer G)}
    (h : ∀ a ∈ l, Stable J (GeneratorCoset.interpret a).solutions) :
    Stable J (Listed.all l) :=
  fun _ _ hv hw a ha => h a ha (hv a ha) hw

end GI.Vector.Homogeneous.Terminal
