module

public import GIMachine.Window.Diagonal

@[expose] public section

/-!
# Comparing diagonal access with the original lift

The product action is faithful, including on the empty domain. Thus
the lifts of the retained generators and representative are unique.
Every auxiliary kernel generator is the identity, which the right-to-left
membership scan removes before inspecting any of the original rows.
-/

namespace GI.RAM.Window

open GI.Faithful GI.Faithful.Window

variable {d : ℕ} (x : Input d)

theorem action_injective : Function.Injective (action x) := by
  intro a b he
  have h (i : Fin x.degree) :
      (a.1.val i,a.2.val i) = (b.1.val i,b.2.val i) := by
    apply finProdFinEquiv.injective
    rw [← action_pair,← action_pair,he]
  exact Prod.ext (Subtype.ext (Equiv.ext fun i => (Prod.mk.inj (h i)).1))
    (Subtype.ext (Equiv.ext fun i => (Prod.mk.inj (h i)).2))

theorem kernel_identity (g : Pair x) (hg : g ∈ (restricted x).kernel) : g = 1 := by
  have hu : g ∈ listGroup (restricted x).kernel := Subgroup.subset_closure hg
  rw [(restricted x).kernel_eq] at hu
  exact action_injective x (hu.2.trans (map_one (action x)).symm)

theorem source_pair {a : GeneratorCoset x.cover.group} (ha : a.solutions = x.target) :
    (a.rep,a.rep) ∈ (source x).solutions ∧
      ∀ g ∈ a.generators, (g,g) ∈ listGroup (source x).generators := by
  have hs (g : x.cover.group) (hg : g ∈ a.solutions) : (g,g) ∈ (source x).solutions :=
    (source_iff x _).mpr (show g ∈ x.target from ha ▸ hg)
  have hw := hs a.rep (mem_rightSet_self _ _)
  refine ⟨hw,fun g hg => ?_⟩
  have hu : g*a.rep ∈ a.solutions :=
    (mul_mem_rightSet g a.rep _).mpr (Subgroup.subset_closure hg)
  have ht := hs _ hu
  change (g,g)*(a.rep,a.rep) ∈ RightSet _ _ at ht
  rw [rightSet_eq_of_mem hw] at ht
  exact (mul_mem_rightSet _ _ _).mp ht

theorem lift_row {a : GeneratorCoset x.cover.group} (ha : a.solutions = x.target)
    (g : x.cover.group) (hg : g ∈ a.generators) :
    (restricted x).pick (diagonalAction x g) = (g,g) := by
  apply action_injective x
  exact (restricted x).maps _ ⟨(g,g),(source_pair x ha).2 _ hg,rfl⟩

theorem lift_shift {a : GeneratorCoset x.cover.group} (ha : a.solutions = x.target) :
    (restricted x).representative (source x).rep (diagonalAction x a.rep) =
      (a.rep,a.rep) := by
  apply action_injective x
  refine (restricted x).representative_maps ?_
  rw [mem_rightSet]
  exact ⟨(a.rep,a.rep) * (source x).rep⁻¹,(source_pair x ha).1,by
    rw [map_mul,map_inv]
    rfl⟩

def extra := (restricted x).kernel.map (MonoidHom.fst _ _)

theorem first_diagonal {a : GeneratorCoset x.cover.group} (ha : a.solutions = x.target) :
    first x (expand (x.numberedReply (some a))) =
      some ⟨a.generators ++ extra x,a.rep⟩ := by
  have hh : expand (x.numberedReply (some a)) =
      some (a.project (diagonalAction x)) := by
    simp only [expand,Internal.numberedReply,Option.map_some,GeneratorCoset.project,List.map_map]
    rfl
  have ht : (a.generators.map (diagonalAction x)).map (restricted x).pick =
      a.generators.map (fun g => (g,g)) := by
    rw [List.map_map]
    exact List.map_congr_left (lift_row x ha)
  rw [hh,first,lift,Lifts.pullAnswer,Option.map_some,Option.map_some,Lifts.pull,
    GeneratorCoset.project,GeneratorCoset.project,ht,lift_shift x ha,List.map_append,List.map_map]
  change some (GeneratorCoset.mk (a.generators.map id ++ extra x) a.rep) = _
  rw [List.map_id]

end GI.RAM.Window
