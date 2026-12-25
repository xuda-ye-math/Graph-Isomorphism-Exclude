module

public import GIReduce.Algebra.Finite.Cost.Selector.Orbit
public import GIReduce.Algebra.Finite.Cost.Selector.Ranges

@[expose] public section

/-!
# Kernel and block rows after choosing a primitive quotient

Use the supplied list of quotient points, with repetitions, both for
the pointwise stabilizer and for the row families. Once the computed
relation has been materialized, comparing two quotient points is a
relation lookup. The program treats each such comparison as one request.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Partition

open Module PermutationProgram

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {N : Frame.{u,v} p P} {c : Capacity P} {h : ℕ} (e : Fits c N h)
    {Y : Type*} [Fintype Y] [DecidableEq Y] (τ : RightAction N.G Y) (ys : List Y)

def kernelUnits (d b g : ℕ) := pointwiseUnits (d+b^2) (b^2+b) g

include e in
theorem kernel_spec (hy : ∀ y, y ∈ ys) (hb : ys.length ≤ c.b^2) :
    Computes (N.π.sum τ) (pointwise (ys.map Sum.inr) (N.points.map Sum.inl) N.gens)
      (N.π.kernelList τ N.points ys N.gens)
      (kernelUnits (Fintype.card P) c.b c.g) := by
  have hl : (ys.map (Sum.inr (α := P))).length + (N.points.map (Sum.inl (β := Y))).length ≤
      c.b^2+c.b := by simpa only [List.length_map] using Nat.add_le_add hb e.points
  refine (pointwise_spec (N.π.sum τ) _ _ hl _ e.count).relax ?_
  have hf : Function.Surjective ys.get := fun y => List.mem_iff_get.mp (hy y)
  have hi := Fintype.card_le_of_surjective ys.get hf
  rw [Fintype.card_fin] at hi
  rw [Fintype.card_sum]
  exact pointwiseUnits_mono (Nat.add_le_add_left (hi.trans hb) _) le_rfl le_rfl

variable {B : Subalgebra (ZMod p) (End (ZMod p) N.V)} {r : Setoid (Label B)}
    [DecidableRel r.r] (σ : RightAction N.G (Quotient r))
    (xs : List (Label B)) (hx : xs.length ≤ c.b^2)

def part (b : Quotient r) := xs.filter fun i => decide (Quotient.mk r i = b)

omit [DecidableEq P] in
include hx in
theorem part_spec (b : Quotient r) :
    Computes σ (select (fun i => same (Quotient.mk r i) b) xs) (part xs b) (c.b^2) := by
  refine (select_spec (fun i => Computes.same σ (Quotient.mk r i) b) xs).relax ?_
  rwa [Nat.mul_one]

def blockLimit (b : ℕ) := b^2 + Ranges.rangeLimit b

def block (b : Quotient r) : Fee (blockLimit c.b) :=
  plus ⟨_,(part_spec σ xs hx b).bound⟩ (Ranges.rangeFee e (part xs b)
    (List.filter_sublist.length_le.trans hx))

def family : ∀ ys : List (Quotient r), Fee (ys.length*blockLimit c.b)
  | [] => free _
  | b::bs => by
    rw [List.length_cons,Nat.succ_mul]
    exact plus (family bs) (block e σ xs hx b)

def blocks (ys : List (Quotient r)) (hy : ys.length ≤ c.b^2) :
    Fee (c.b^2*blockLimit c.b) :=
  let f := family e σ xs hx ys
  ⟨f.val,f.property.trans (Nat.mul_le_mul_right _ hy)⟩

end GI.FiniteAlgebra.Dispatch.Cost.Partition
