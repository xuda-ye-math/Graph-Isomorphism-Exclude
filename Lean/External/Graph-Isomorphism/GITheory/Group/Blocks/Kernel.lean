module

public import GITheory.Group.Blocks.Search
public import GITheory.Group.Maps.Actions

@[expose] public section

/-!
# Explicit block kernels and lifted quotient generators

The computed partition has a decidable relation on the original finite
type. The quotient action is therefore a usable auxiliary action for
the stabilizer chain. Repeated quotient points in the supplied base are
harmless and do not require selecting a transversal first.
-/

namespace GI.Blocks

variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X] [Nontrivial X]
  (ρ : RightAction G X) (points : List X) (s : List G)
  (hpts : ∀ x, x ∈ points) (hgen : listGroup s = ⊤)

instance partitionDecidable : DecidableRel (partition ρ points s hpts).r :=
  fun x y => inferInstanceAs (Decidable ((x, y) ∈ search ρ points s))

/-- Computed block action, with the proof that generators suffice for
invariance erased from the program. -/
def blockAction : RightAction G (Quotient (partition ρ points s hpts)) :=
  ρ.onBlocks _ (search_maximal ρ points s hpts hgen).invariant

def blockPoints : List (Quotient (partition ρ points s hpts)) :=
  points.map (Quotient.mk (partition ρ points s hpts))

theorem blockPoints_cover : ∀ y, y ∈ blockPoints ρ points s hpts := by
  intro y
  induction y using Quotient.inductionOn with
  | _ x => exact List.mem_map_of_mem (hpts x)

def kernelList : List G :=
  ρ.kernelList (blockAction ρ points s hpts hgen) points (blockPoints ρ points s hpts) s

/-- Each returned permutation is paired with the original generator
that maps to it. -/
def liftedGenerators : List (G × Equiv.Perm (Quotient (partition ρ points s hpts))) :=
  s.map fun g => (g, (blockAction ρ points s hpts hgen).toPerm g)

theorem liftedGenerators_correct :
    let π := (blockAction ρ points s hpts hgen).toPerm
    let pairs := liftedGenerators ρ points s hpts hgen
    pairs.map Prod.fst = s ∧ listGroup (pairs.map Prod.snd) = π.range ∧
      ∀ p ∈ pairs, π p.1 = p.2 := by
  dsimp only [liftedGenerators]
  rw [List.map_map, List.map_map]
  refine ⟨List.map_id s, ?_, ?_⟩
  · exact RightAction.block_generators _ _ hgen
  · intro p hp
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hp
    rfl

variable (hρ : Function.Injective ρ.toPerm)
include hρ

theorem kernelList_correct :
    listGroup (kernelList ρ points s hpts hgen) = (blockAction ρ points s hpts hgen).toPerm.ker := by
  rw [kernelList, RightAction.kernelList_correct _ _ _ _ _
    (blockPoints_cover ρ points s hpts) (ρ.sum_base_of_faithful _ _ _ hpts hρ _),
    hgen, top_inf_eq]

theorem kernelList_iff (g : G) :
    g ∈ listGroup (kernelList ρ points s hpts hgen) ↔
      ∀ x, (ρ.act x g, x) ∈ search ρ points s := by
  rw [kernelList_correct ρ points s hpts hgen hρ]
  exact RightAction.block_kernel _ _

theorem kernelList_length :
    (kernelList ρ points s hpts hgen).length ≤
      s.length + (2 * points.length) * (2 * Fintype.card X) := by
  have hq := (search_maximal ρ points s hpts hgen).card.2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hq
  apply (RightAction.kernelList_length _ _ _ _ _
    (ρ.sum_base_of_faithful _ _ _ hpts hρ _)).trans
  rw [blockPoints, List.length_map, two_mul, two_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left hq _)) _

end GI.Blocks
