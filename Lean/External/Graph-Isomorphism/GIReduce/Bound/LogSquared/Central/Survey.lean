module

public import GIReduce.Bound.LogSquared.Central.Reserve
public import GIReduce.Vector.Affine.Quartic.Scan
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Chief.Chain

@[expose] public section

/-!
# Simultaneous compact action and homogeneous chief series

A successful packing need not certify every term of a chief series.
Inspect these terms before accepting the last restriction. Either
kind of interruption strictly decreases the same normalized weight.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

namespace Survey
open GI.Vector.Affine.Frame.ChiefRoute

variable [DecidableEq P]

def inspect (N : Frame.{0,0} p P d) (hs : N.action.Simple) (hn : 0 < N.dimension) :
    ChiefRoute.Inspection N := by
  let L := Frame.Chief.search N hs hn
  refine ⟨L.answer,L.rounds + L.inspections + L.steps + L.refinements,?_⟩
  rw [L.checks]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add L.length (Nat.succ_le_succ L.length))
    (L.work.trans (Nat.mul_le_mul_right _ L.length))) (L.cuts.trans (Nat.mul_le_mul_right _ L.length))

structure Ledger (N : Frame.{0,0} p P d) [DecidableEq P] (r m : ℕ) where
  tally : Tally d (Fintype.card P) (m * N.dimension^2) (Compact N r)
  series : tally.result.val.last.child.Chief
  fee : ℕ
  bound : fee ≤ m * scanLimit (Fintype.card P)

def descend (main : CFSG) (r m : ℕ) (N : Frame.{0,0} p P d)
    (hs : N.action.Simple) (hn : 0 < N.dimension) (hw : N.action.weight ≤ m) :
    Ledger N r m := by
  cases m with
  | zero => exact False.elim ((N.action.weight_pos (N.commutant_field hs hn)).not_ge hw)
  | succ m =>
    let b := assemble hs hn main r
    let next (C : N.StrictRestriction) (fee : ℕ) (hf : fee ≤ scanLimit (Fintype.card P)) :
        Ledger N r (m+1) :=
      let y := descend main r m C.child C.simple C.positive
        (Nat.le_of_lt_succ ((C.weight_lt C.strict).trans_le hw))
      let t : Tally d (Fintype.card P) ((m+1)*N.dimension^2) (Compact N r) :=
        b.push y.tally (fun z => ⟨⟨C.comp z.val.last,z.val.packed⟩,z.property⟩) (by
          rw [Nat.succ_mul]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left C.smaller _)) _)
      ⟨t,y.series,y.fee+fee,by rw [Nat.succ_mul]; exact Nat.add_le_add y.bound hf⟩
    match b.result with
    | .restrict C => exact next C 0 (Nat.zero_le _)
    | .packed A =>
      let z := inspect N hs hn
      match z.answer with
      | .inl C => exact next C z.fee z.bound
      | .inr F =>
        let t : Tally d (Fintype.card P) ((m+1)*N.dimension^2) (Compact N r) :=
          ⟨⟨⟨Restriction.refl N hs hn,A.val⟩,A.property⟩,b.scans,b.rounds,b.steps,b.listed,b.limit,
            b.bound.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),b.length,b.work⟩
        exact ⟨t,F,z.fee,z.bound.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩

def run (main : CFSG) (r : ℕ) (N : Frame.{0,0} p P d)
    (hs : N.action.Simple) (hn : 0 < N.dimension) : Ledger N r N.dimension :=
  descend main r N.dimension N hs hn (by rw [N.dimension_eq]; exact N.action.weight_le)

end Survey
end GI.LogSquared.Central
