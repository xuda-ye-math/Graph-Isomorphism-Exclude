module

public import GIReduce.Algebra.Finite.Cost.Selector.Kernel
public import GIReduce.Algebra.Finite.Cost.Preimage.Visits

@[expose] public section

/-!
# Charges following a successful label split

For a proper orbit, pay for the sum of its ranges. Otherwise pay
for the partition, its kernel and every materialized block range.
The commuting selector instead computes a single range or one
cyclic submodule.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Partition

open Module Solvable
open scoped IsMulCommutative

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {N : Frame.{u,v} p P} {c : Capacity P} {k : ℕ} (e : Fits c N k)

def blockUnits (d b g : ℕ) :=
  units (b^2) g + (kernelUnits d b g + b^2*blockLimit b)

def labelUnits (d b g : ℕ) :=
  transitiveUnits (b^2) g + (Ranges.rangeLimit b + blockUnits d b g)

section Labels

variable {B : Subalgebra (ZMod p) (End (ZMod p) N.V)}
    [Fintype (Label B)] [DecidableEq (Label B)] [Nontrivial (Label B)]
    (h : N.action.Normalizes B) (xs : List (Label B)) (hx : ∀ x, x ∈ xs)
    (hl : xs.length ≤ c.b^2)

def system : Fee (blockUnits (Fintype.card P) c.b c.g) :=
  let ρ := N.action.onLabels h
  let σ := Blocks.blockAction ρ xs N.gens hx N.generated
  let ys := Blocks.blockPoints ρ xs N.gens hx
  have hy := Blocks.blockPoints_cover ρ xs N.gens hx
  have hb : ys.length ≤ c.b^2 := (List.length_map ..).le.trans hl
  plus ⟨_,(program_spec xs N.gens ρ hl e.count hx).bound⟩
    (plus ⟨_,(kernel_spec e σ ys hy hb).bound⟩ (blocks e σ xs hl ys hb))

def onLabels (x : Label B) : Fee (labelUnits (Fintype.card P) c.b c.g) := by
  let ρ := N.action.onLabels h
  have hsur : Function.Surjective xs.get := fun i => List.mem_iff_get.mp (hx i)
  have hd := Fintype.card_le_of_surjective xs.get hsur
  rw [Fintype.card_fin] at hd
  have hb := hd.trans hl
  refine plus ⟨_,(transitive_spec ρ x N.gens hb e.count xs hl).bound⟩ ?_
  by_cases ht : N.transitiveTest h x xs
  · exact plus (free _) (system e h xs hx hl)
  · exact plus (Ranges.rangeFee e (N.orbitList h x) (points_length ρ x N.gens hb)) (free _)

end Labels

def stage (hn : 0 < N.dimension) (X : N.Stage) :
    Fee (labelUnits (Fintype.card P) c.b c.g) := by
  let B := N.algebra X.A
  let d := N.algebraData X.a
  let _ := d.decEq
  have := N.dimension_pos_iff.mp hn
  have := N.algebra_commutes X.commutes
  have := N.finite_algebra X.A
  have := X.normalA
  by_cases ht : reducedTest d
  · have := (reducedTest_iff d).mp ht
    let _ := labelType d
    by_cases hm : Fintype.card (Label B) ≤ 1
    · exact free _
    · have := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_not_ge hm)
      let x := (labels d).head (labels_nonempty _ (labels_full d) (lt_of_not_ge hm))
      have hl := (labels_length d).trans ((N.algebraData_lengths X.a).2.le.trans e.pairCount)
      exact onLabels e (N.algebra_normal X.A) _ (labels_full d) hl x
  · exact free _

def simple (ha : N.Abelian) : Fee (Ranges.cyclicLimit c.b+c.b) := by
  by_cases hn : 0 < N.dimension
  · let d := data N
    let _ := d.decEq
    have := N.dimension_pos_iff.mp hn
    have := N.commutes ha
    have := N.finite_operators
    by_cases ht : reducedTest d
    · have := (reducedTest_iff d).mp ht
      let _ := labelType d
      by_cases hm : Fintype.card (Label N.action.operators) ≤ 1
      · exact plus (Ranges.cyclicFee e (N.nonzero hn).val) (free _)
      · let x := (labels d).head (labels_nonempty _ (labels_full d) (lt_of_not_ge hm))
        exact plus (free _) (Ranges.partFee e x)
    · exact free _
  · exact free _

def phase (d b g z : ℕ) :=
  z*labelUnits d b g + (Ranges.cyclicLimit b + b)

def rates (p : ℕ) [Fact p.Prime] (c : Capacity P) : Rates.{u,v} p c where
  phase := phase (Fintype.card P) c.b c.g (stageRate P)
  body := 0
  start _ := free _
  main e hn := plus (stagesFee hn (stage e hn)) (free _)
  simple e ha := plus (free _) (simple e ha)
  narrow _ _ _ := free _
  affine _ _ _ := free _
  subspace _ _ _ _ := free _
  cut _ _ _ _ _ _ := free _
  gather _ _ _ _ _ _ := free _

end GI.FiniteAlgebra.Dispatch.Cost.Partition
