module

public import GIReduce.Vector.Affine.Principal.Packing

@[expose] public section

/-!
# Collecting layers until a restriction or a scalar kernel

The recursion uses the computed dimension squared for fuel. The relative
algebra degrees are used only in proofs. Each scan contributes its actual
round and step counts, including scans that result in a restriction.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

variable {a R : ℕ} {K : N.NormalNode}

inductive Outcome (N : Frame.{0,0} p P d) (K : N.NormalNode) (a R : ℕ)
  | packed (B : N.Packing K a R)
  | restrict (C : N.StrictRestriction)

structure Tally (d n k : ℕ) (α : Type 1) where
  result : α
  scans : ℕ
  rounds : ℕ
  steps : ℕ
  listed : ℕ
  limit : listed ≤ scans * Tables.Fixed.Recognition.listingBound d n
  bound : scans ≤ k
  length : rounds ≤ scans * n ^ 2
  work : steps ≤ rounds * (n ^ 2 + 1)

def Tally.single {α : Type 1} {k : ℕ} (b : N.SearchLedger K (Fintype.card P ^ 2))
    (x : α) : Tally d (Fintype.card P) (k+1) α :=
  ⟨x,1,b.rounds,b.steps,0,Nat.zero_le _,Nat.succ_pos _,by rw [one_mul]; exact b.bound,b.work⟩

def Tally.append {α β : Type 1} {k : ℕ} (b : N.SearchLedger K (Fintype.card P ^ 2))
    (y : Tally d (Fintype.card P) k α) (A : N.Advance K a R) (f : α → β) :
    Tally d (Fintype.card P) (k+1) β where
  result := f y.result
  scans := y.scans+1
  rounds := y.rounds+b.rounds
  steps := y.steps+b.steps
  listed := y.listed+A.listed
  limit := by rw [Nat.succ_mul]; exact Nat.add_le_add y.limit A.limit
  bound := Nat.succ_le_succ y.bound
  length := by rw [Nat.succ_mul]; exact Nat.add_le_add y.length b.bound
  work := by rw [add_mul]; exact Nat.add_le_add y.work b.work

variable [DecidableEq P] (hs : N.action.Simple) (hn : 0 < N.dimension)

def collect (h : Simple.ExceptionalAut.{0} d a) (R : ℕ) (hs : N.action.Simple)
    (hn : 0 < N.dimension) (k : ℕ) (K : N.NormalNode) (hk : N.action.slotDegree K.group ≤ k) :
    Tally d (Fintype.card P) k (N.Outcome K a R) := by
  have he := N.commutant_field hs hn
  have := N.dimension_pos_iff.mp hn
  cases k with
  | zero => exact False.elim ((N.action.slotDegree_pos he _).not_ge hk)
  | succ k =>
    let b := findLayer K hs hn
    let next (A : N.Advance K a R) : Tally d (Fintype.card P) (k+1) (N.Outcome K a R) :=
      let t := collect h R hs hn k A.next (Nat.le_of_lt_succ ((A.strict he hs).trans_le hk))
      t.append b A (fun
        | .packed B => .packed (Packing.prepend he hs A B)
        | .restrict r => .restrict r)
    match b.answer with
    | .scalar hc => exact Tally.single b (.packed (Packing.finish he hc))
    | .restrict r => exact Tally.single b (.restrict r)
    | .abelian u => exact next (u.advance he)
    | .perfect u => exact next (u.advance he hs h)

def initial (N : Frame.{0,0} p P d) : N.NormalNode where
  group := ⊤
  normal := inferInstance
  gens := N.domain.reduce N.gens
  generated := by rw [N.domain.reduce_eq,N.generated]
  short := N.domain.reduce_bound _

def assemble (h : Simple.ExceptionalAut.{0} d a) (R : ℕ) :
    Tally d (Fintype.card P) (N.dimension ^ 2) (N.Outcome N.initial a R) :=
  collect h R hs hn _ N.initial (by rw [N.dimension_eq]; exact N.action.slotDegree_le _)

end GI.Vector.Affine.Frame
