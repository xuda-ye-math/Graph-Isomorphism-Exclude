module

public import GIReduce.Vector.Affine.Principal.Collect

@[expose] public section

/-!
# One chain of subgroup restrictions

The resulting subgroup and projection are composed during unwinding.
Only one final homogeneous presentation needs to be used for all pairs
of rows. The field-normalized dimension decreases at each recursive call.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

variable {a R : ℕ} [DecidableEq P]

omit [DecidableEq P] in
theorem Restriction.smaller (C : N.Restriction) : C.child.dimension ≤ N.dimension := by
  rw [C.child.dimension_eq,N.dimension_eq]
  exact LinearMap.finrank_le_finrank_of_surjective C.onto

structure Chain (N : Frame.{0,0} p P d) (a R : ℕ) where
  last : N.Restriction
  packed : last.child.Packing last.child.initial a R

def Tally.push {α β γ : Type 1} {n k l m : ℕ} (x : Tally d n k α) (y : Tally d n l β)
    (f : β → γ) (h : l+k ≤ m) : Tally d n m γ where
  result := f y.result
  scans := y.scans+x.scans
  rounds := y.rounds+x.rounds
  steps := y.steps+x.steps
  listed := y.listed+x.listed
  limit := by rw [add_mul]; exact Nat.add_le_add y.limit x.limit
  bound := (Nat.add_le_add y.bound x.bound).trans h
  length := by rw [add_mul]; exact Nat.add_le_add y.length x.length
  work := by rw [add_mul]; exact Nat.add_le_add y.work x.work

def build (h : Simple.ExceptionalAut.{0} d a) (R : ℕ) (k : ℕ) (N : Frame.{0,0} p P d)
    (hs : N.action.Simple) (hn : 0 < N.dimension) (hw : N.action.weight ≤ k) :
    Tally d (Fintype.card P) (k * N.dimension ^ 2) (N.Chain a R) := by
  cases k with
  | zero =>
    exact False.elim ((N.action.weight_pos (N.commutant_field hs hn)).not_ge hw)
  | succ k =>
    let b := assemble hs hn h R
    match b.result with
    | .packed A =>
      exact ⟨⟨Restriction.refl N hs hn,A⟩,b.scans,b.rounds,b.steps,b.listed,b.limit,
        b.bound.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),b.length,b.work⟩
    | .restrict C =>
      let y := build h R k C.child C.simple C.positive
        (Nat.le_of_lt_succ ((C.weight_lt C.strict).trans_le hw))
      exact b.push y (fun z => ⟨C.comp z.last,z.packed⟩) (by
        rw [Nat.succ_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left C.smaller _)) _)

def chain (N : Frame.{0,0} p P d) (h : Simple.ExceptionalAut.{0} d a)
    (R : ℕ) (hs : N.action.Simple) (hn : 0 < N.dimension) :
    Tally d (Fintype.card P) (N.dimension * N.dimension ^ 2) (N.Chain a R) :=
  build h R N.dimension N hs hn (by rw [N.dimension_eq]; exact N.action.weight_le)

namespace Chain

variable (C : N.Chain a R)

theorem slots : C.packed.slots ≤ Nat.log 2 (N.dimension^2) := by
  refine Nat.le_log_of_pow_le (by decide) (C.packed.charge.trans ?_)
  refine (C.last.child.action.slotDegree_le _).trans ?_
  rw [← C.last.child.dimension_eq]
  exact Nat.pow_le_pow_left C.last.smaller _

theorem kept {k : ℕ} (hR : 1 < R) (h : N.dimension ≤ R^k) : C.packed.kept ≤ 8*k := by
  refine (Nat.pow_le_pow_iff_right hR).mp (C.packed.retain.trans ?_)
  have hx := C.last.child.action.slotDegree_le C.last.child.initial.group
  rw [← C.last.child.dimension_eq] at hx
  refine (Nat.pow_le_pow_left (hx.trans (Nat.pow_le_pow_left (C.last.smaller.trans h) 2)) 4).trans ?_
  rw [← pow_mul,← pow_mul,show k*(2*4) = 8*k by omega]

theorem letters {k : ℕ} (hR : 1 < R) (h : N.dimension ≤ R^k) :
    C.packed.packet.cover.count ≤ 8*k*d :=
  C.packed.letters.trans (Nat.mul_le_mul_right _ (C.kept hR h))

theorem kernel : C.packed.map.ker ≤ C.last.child.Scalars :=
  fun _ hg => C.packed.kernel ⟨Subgroup.mem_top _,hg⟩

end Chain
end GI.Vector.Affine.Frame
