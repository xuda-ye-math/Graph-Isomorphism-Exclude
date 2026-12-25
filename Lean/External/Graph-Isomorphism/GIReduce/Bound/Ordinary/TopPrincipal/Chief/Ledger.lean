module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Next
public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Tail

@[expose] public section

/-!
# Work counters for a bounded chief scan

Each strict increase consumes one round. One initial inspection and one
inspection per round cover both complete and interrupted scans. The step
counter belongs to the original abelian/perfect search, while refinements
count conjugation-module selections in the abelian branch.
-/

namespace GI.Vector.Affine.Frame.Chief

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {B U : N.NormalNode}

structure Ledger (N : Frame.{0,0} p P d) {α : Type} (size : α → ℕ) (k : ℕ) where
  answer : N.StrictRestriction ⊕ α
  rounds : ℕ
  steps : ℕ
  refinements : ℕ
  inspections : ℕ
  length : rounds ≤ k
  work : steps ≤ rounds * (Fintype.card P ^ 2 + 1)
  cuts : refinements ≤ rounds * Fintype.card P ^ 2
  checks : inspections = rounds + 1
  success : ∀ x, answer = .inr x → size x = rounds

namespace Ledger

variable {α β : Type} {s : α → ℕ} {t : β → ℕ} {k : ℕ}

def interrupted (r : N.StrictRestriction) : Ledger N s k :=
  ⟨.inl r,0,0,0,1,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,rfl,fun _ h => by cases h⟩

def terminal (ht : B.group = ⊤) (hc : N.action.layerCenter B.group = N.action.intertwiners ⊤) :
    Ledger N (Tail.n (B := B)) k where
  answer := .inr (Tail.finish ht hc)
  rounds := 0
  steps := 0
  refinements := 0
  inspections := 1
  length := Nat.zero_le _
  work := Nat.zero_le _
  cuts := Nat.zero_le _
  checks := rfl
  success := by rintro _ h; cases h; rfl

def map (L : Ledger N s k) (f : α → β) (hf : ∀ x, t (f x) = s x) : Ledger N t k where
  answer := L.answer.map id f
  rounds := L.rounds
  steps := L.steps
  refinements := L.refinements
  inspections := L.inspections
  length := L.length
  work := L.work
  cuts := L.cuts
  checks := L.checks
  success := by
    intro y h
    cases he : L.answer with
    | inl r => rw [he] at h; cases h
    | inr x =>
      rw [he] at h
      cases h
      exact (hf x).trans (L.success x he)

def extend (L : Ledger N (Tail.n (B := U)) k) (h : N.ChiefLink B U)
    (hc : N.action.layerCenter B.group = N.action.intertwiners ⊤)
    (a b : ℕ) (ha : a ≤ Fintype.card P ^ 2 + 1) (hb : b ≤ Fintype.card P ^ 2) :
    Ledger N (Tail.n (B := B)) (k+1) where
  answer := L.answer.map id fun T => T.prepend h hc
  rounds := L.rounds+1
  steps := L.steps+a
  refinements := L.refinements+b
  inspections := L.inspections+1
  length := Nat.succ_le_succ L.length
  work := by rw [Nat.succ_mul]; exact Nat.add_le_add L.work ha
  cuts := by rw [Nat.succ_mul]; exact Nat.add_le_add L.cuts hb
  checks := congrArg Nat.succ L.checks
  success := by
    intro y hy
    cases he : L.answer with
    | inl r => rw [he] at hy; cases hy
    | inr x =>
      rw [he] at hy
      cases hy
      exact congrArg Nat.succ (L.success x he)

end Ledger
end GI.Vector.Affine.Frame.Chief
