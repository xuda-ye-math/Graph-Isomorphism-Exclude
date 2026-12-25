module

public import GIReduce.Vector.Homogeneous.Quartic.System.Construct
public import GIReduce.Algebra.Finite.Cost.Power.Selector

@[expose] public section

/-!
# Charged primitive partition on a permutation cover

The label orbit is defined on the denoted group. The partition program
operates on its cover, whose equality test is available. No inverse of the
denotation map or equality procedure for its target is required.
-/

namespace GI.Vector.Homogeneous.Split.Probe

open GI.FiniteAlgebra GI.FiniteAlgebra.PermutationProgram
open GI.FiniteAlgebra.Dispatch.Cost
open GI.FiniteAlgebra.Dispatch.Cost.Power

variable {X G H : Type} [Group G] [Group H] (σ : RightAction G X)
    (π : H →* G) (xs : List X) (s : List H)

theorem letters_map : Sift.letters (s.map π) = (Sift.letters s).map π := by
  simp [Sift.letters,List.map_map,Function.comp_def]

variable [Fintype X] [DecidableEq X]

theorem pass_map : Blocks.pass (σ.comap π) xs s = Blocks.pass σ xs (s.map π) := by
  funext R
  ext z
  rw [Blocks.mem_pass,Blocks.mem_pass,letters_map]
  simp only [List.mem_map]
  constructor
  · rintro (h|h|h|h|⟨a,ha,he⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    exact .inr (.inr (.inr (.inr ⟨π a,⟨a,ha,rfl⟩,he⟩)))
  rintro (h|h|h|h|⟨_,⟨a,ha,rfl⟩,he⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  exact .inr (.inr (.inr (.inr ⟨a,ha,he⟩)))

theorem close_map : Blocks.close (σ.comap π) xs s = Blocks.close σ xs (s.map π) := by
  funext R
  rw [Blocks.close,Blocks.close,pass_map]

theorem pick_map : Blocks.pick (σ.comap π) xs s = Blocks.pick σ xs (s.map π) := by
  funext R
  simp only [Blocks.pick,close_map]

theorem merge_map : Blocks.merge (σ.comap π) xs s = Blocks.merge σ xs (s.map π) := by
  funext R
  simp only [Blocks.merge,pick_map,close_map]

theorem search_map : Blocks.search (σ.comap π) xs s = Blocks.search σ xs (s.map π) := by
  rw [Blocks.search,Blocks.search,merge_map,close_map]

variable [Nontrivial X] [DecidableEq H] (hx : ∀ x, x ∈ xs)

def program := Partition.program xs s

theorem program_iff (x y : X) :
    (x,y) ∈ (program xs s).run (service (σ.comap π)) ↔
      Blocks.partition σ xs (s.map π) hx x y := by
  rw [program,Partition.relation_iff xs s _ hx]
  change (x,y) ∈ Blocks.search _ _ _ ↔ (x,y) ∈ Blocks.search _ _ _
  rw [search_map]

/-- Extra slots cover the first-occurrence numbering and adding the
summand of each label to each block projector. -/
def price (b g : ℕ) := Partition.units b g + (b*b*(b+g+4) + 1)

include hx in
theorem requests :
    ((program xs s).requests (service (σ.comap π))).length ≤ price xs.length s.length :=
  (Partition.program_spec xs s (σ.comap π) le_rfl le_rfl hx).bound.trans (Nat.le_add_right _ _)

theorem price_le {n b g : ℕ} (hn : 16 ≤ n) (hb : b ≤ n^6) (hg : g ≤ n^12) :
    price b g ≤ n^96 := by
  let B : Power.Base := ⟨n,hn⟩
  let _ : Bound B b 6 := ⟨hb⟩
  let _ : Bound B g 12 := ⟨hg⟩
  unfold price
  have estimate : Bound B (Partition.units b g + (b*b*(b+g+4) + 1)) _ := inferInstance
  exact estimate.bound.trans (Nat.pow_le_pow_right (by omega : 0 < n) (by decide))

end GI.Vector.Homogeneous.Split.Probe
