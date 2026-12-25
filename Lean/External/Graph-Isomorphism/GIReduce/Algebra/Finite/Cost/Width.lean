module

public import GIReduce.Algebra.Finite.Selection.Run

@[expose] public section

/-!
# List sizes at cuts and block restrictions

All lengths refer to actual lists. A block list may contain duplicates
because the quotient map is applied to a complete label list. Its
length still bounds the number of blocks and the additional points in
the stabilizer chain.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame

open Module Solvable
open scoped IsMulCommutative

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] (N : Frame p P)

def width := max N.coords.gens.length N.coords.tests.length

def pairs := N.coords.gens.length * N.coords.tests.length

def added := (N.pairs + N.points.length) * (Fintype.card P + N.pairs)

theorem dimension_width : N.dimension ≤ N.width :=
  (echelon_length _ _).trans (le_max_right _ _)

theorem pairs_bound : N.pairs ≤ N.width^2 := by
  rw [pow_two]
  exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)

def SimpleChoice.fits : N.SimpleChoice → Prop
  | .base _ => True
  | .cut C => C.rows.length ≤ N.width

def Decision.fits : N.Decision → Prop
  | .cut C => C.rows.length ≤ N.width
  | .commuting s _ _ => s.length ≤ Nat.card P * Nat.card P
  | .blocks s m _ _ B => m ≤ B.size ∧ B.size ≤ N.pairs ∧
      (∀ i, (B.block i).length ≤ N.width) ∧ s.length ≤ N.gens.length + N.added

theorem cyclic_fits (d : Coordinates (ZMod p) N.action.operators) (hn : 0 < N.dimension)
    (ha : N.Abelian) [IsDomain N.action.operators] :
    SimpleChoice.fits N (N.cyclicChoice d hn ha) := by
  simp only [cyclicChoice]
  split
  · trivial
  · exact (N.cyclic_length d _).trans (le_max_right _ _)

theorem abelian_fits (hn : 0 < N.dimension) (ha : N.Abelian) :
    SimpleChoice.fits N (N.abelianChoice hn ha) := by
  have := N.commutes ha
  simp only [abelianChoice]
  split
  · split
    · rename_i h hm
      have := N.dimension_pos_iff.mp hn
      have := N.finite_operators
      have := (reducedTest_iff _).mp h
      let _ := (N.action.opCoordinates N.gens N.coords N.generated).decEq
      let _ := labelType (N.action.opCoordinates N.gens N.coords N.generated)
      have := Fintype.card_le_one_iff_subsingleton.mp hm
      have := domain_of_unique (A := N.action.operators)
      exact N.cyclic_fits _ hn ha
    · refine LE.le.trans ?_ (le_max_left N.coords.gens.length N.coords.tests.length)
      exact le_of_eq (List.length_map ..)
  · refine LE.le.trans ?_ (le_max_left N.coords.gens.length N.coords.tests.length)
    exact (common_lengths _ _).2.le

theorem algebraData_lengths (s : List N.G) :
    (N.algebraData s).gens.length ≤ N.pairs+1 ∧ (N.algebraData s).tests.length = N.pairs :=
  (N.restrict s).action.opCoordinates_length (N.restrict s).gens N.coords (N.restrict s).generated

variable [DecidableEq P] {B : Subalgebra (ZMod p) (End (ZMod p) N.V)}
    [Fintype (Label B)] [DecidableEq (Label B)]

theorem block_fits (h : N.action.Normalizes B) (xs : List (Label B)) (hx : ∀ i, i ∈ xs)
    (ht : (N.action.onLabels h).Transitive) [Finite B] [Nontrivial (Label B)]
    (hl : xs.length ≤ N.pairs) :
    Decision.fits N (N.blockChoice h xs hx ht) := by
  let ρ := N.action.onLabels h
  let r := Blocks.partition ρ xs N.gens hx
  let τ := Blocks.blockAction ρ xs N.gens hx N.generated
  let ys := Blocks.blockPoints ρ xs N.gens hx
  have hy : ∀ z, z ∈ ys := Blocks.blockPoints_cover ρ xs N.gens hx
  have hn : ys.length ≤ N.pairs := by
    unfold ys Blocks.blockPoints
    rwa [List.length_map]
  have hm : Fintype.card (Quotient r) ≤ ys.length := by
    have hs : Function.Surjective ys.get := fun y => List.mem_iff_get.mp (hy y)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective ys.get hs
  refine ⟨hm,hn,fun i => ?_,?_⟩
  · exact (N.partSum_length _).trans (le_max_right _ _)
  · exact (N.π.kernelList_length τ N.points ys N.gens
      (N.π.sum_base_of_faithful τ N.points ys N.full N.faithful _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right hn _)
        (Nat.add_le_add_left (hm.trans hn) _)) _)

end GI.FiniteAlgebra.Dispatch.Frame
