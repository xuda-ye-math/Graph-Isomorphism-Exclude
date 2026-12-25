module

public import GIReduce.Vector.Affine.Principal.Chain
public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Basic

@[expose] public section

/-!
# One restriction chain for both layer tests

First collect the centralizer layers. A strict restriction at this
stage avoids the chief scan. Otherwise the chief scan can require
a further restriction. Either restriction decreases the very same
normalized dimension. During unwinding the projections compose and
only the packing and chief series on the final child are retained.
-/

namespace GI.Vector.Affine.Frame.ChiefRoute

open GI.FiniteAlgebra Module

def scanLimit (n : ℕ) :=
  let m := n ^ 2
  m + (m+1) + m*(m+1) + m*m

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {a R : ℕ}

structure Inspection (N : Frame.{0,0} p P d) where
  answer : N.StrictRestriction ⊕ N.Chief
  fee : ℕ
  bound : fee ≤ scanLimit (Fintype.card P)

abbrev Inspector (p d : ℕ) [Fact p.Prime] (P : Type) [Fintype P] :=
  ∀ (M : Frame.{0,0} p P d), M.action.Simple → 0 < M.dimension → Inspection M

variable (test : Inspector p d P) [DecidableEq P]

structure Step (N : Frame.{0,0} p P d) [DecidableEq P] (a R : ℕ) where
  answer : N.StrictRestriction ⊕ (N.Packing N.initial a R × N.Chief)
  fee : ℕ
  bound : fee ≤ scanLimit (Fintype.card P)

def step (hs : N.action.Simple) (hn : 0 < N.dimension) :
    N.Outcome N.initial a R → Step N a R
  | .restrict C => ⟨.inl C, 0, Nat.zero_le _⟩
  | .packed B =>
    let y := test N hs hn
    ⟨y.answer.map id (fun chief => (B, chief)), y.fee, y.bound⟩

structure Ledger (N : Frame.{0,0} p P d) [DecidableEq P] (a R k : ℕ) where
  tally : Tally d (Fintype.card P) (k * N.dimension ^ 2) (N.Chain a R)
  chief : tally.result.last.child.Chief
  extra : ℕ
  bound : extra ≤ k * scanLimit (Fintype.card P)

def descend (h : Simple.ExceptionalAut.{0} d a) (R : ℕ) (k : ℕ)
    (N : Frame.{0,0} p P d) (hs : N.action.Simple) (hn : 0 < N.dimension)
    (hw : N.action.weight ≤ k) : Ledger N a R k := by
  cases k with
  | zero =>
    exact False.elim ((N.action.weight_pos (N.commutant_field hs hn)).not_ge hw)
  | succ k =>
    let b := assemble hs hn h R
    let w := step test hs hn b.result
    match w.answer with
    | .inr (B, chief) =>
      let t : Tally d (Fintype.card P) ((k+1) * N.dimension ^ 2) (N.Chain a R) :=
        ⟨⟨Restriction.refl N hs hn, B⟩, b.scans, b.rounds, b.steps, b.listed, b.limit,
          b.bound.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), b.length, b.work⟩
      exact ⟨t, chief, w.fee, w.bound.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
    | .inl C =>
      let u := descend h R k C.child C.simple C.positive
        (Nat.le_of_lt_succ ((C.weight_lt C.strict).trans_le hw))
      let t : Tally d (Fintype.card P) ((k+1) * N.dimension ^ 2) (N.Chain a R) :=
        b.push u.tally (fun z => ⟨C.comp z.last, z.packed⟩) (by
          rw [Nat.succ_mul]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left C.smaller _)) _)
      exact ⟨t, u.chief, u.extra + w.fee, by
        rw [Nat.succ_mul]
        exact Nat.add_le_add u.bound w.bound⟩

def chain (N : Frame.{0,0} p P d) (h : Simple.ExceptionalAut.{0} d a)
    (R : ℕ) (hs : N.action.Simple) (hn : 0 < N.dimension) :
    Ledger N a R N.dimension :=
  descend test h R N.dimension N hs hn (by rw [N.dimension_eq]; exact N.action.weight_le)

end GI.Vector.Affine.Frame.ChiefRoute
