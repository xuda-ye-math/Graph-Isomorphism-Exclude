module

public import GIReduce.Vector.Weights.Enumeration.Start

@[expose] public section

/-!
# Two cover rules for the same physical mixed machine

The local rule uses the ordinary seed search. The weighted rule
uses a fixed guide throughout the recursion. Both rules preserve
the ordered nodes, the packet format and the response mechanism.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

open GI.Position.Batches.Mixed GI.Primitive GI.Position.BudgetTest Module

abbrev Policy (ι P : Type) (s ℓ : ℕ) := Option (Vector.Enumeration.Guide ι P (ℓ+height s))

namespace Policy

variable {ι P G F : Type} {s ℓ : ℕ} [Group G] [DecidableEq ι] [Field F]
    (p : Policy ι P s ℓ) (N : Node.{0} G ι P F (ℓ+height s))

def bound : ℕ := match p with
  | none => localRequestBound s ℓ
  | some A => A.clock

def Valid : Prop := match p with
  | none => Pick.SimpleBound ℓ (N.A.outer N.η).range
  | some A => A.Good N

variable [DecidableEq P]

def rule : CoverRule.{0} G ι P F (ℓ+height s) := match p with
  | none => localRule
  | some A => A.rule

def seed : Finset N.X := match p with
  | none => ∅
  | some A => A.seed N

theorem guided (h : p ≠ none) : rule p N = N.surround (seed p N) := by
  cases p
  · contradiction
  rfl

variable [Fintype P] [DecidableEq G] [DecidableEq F] [Finite G]

theorem child (h : Valid p N) (C : N.Cover) (i : C.p.Index) (q : N.Vector C.p i)
    (v : N.Valid C.p i q) (a : N.Coefficients C.p i q) :
    Valid p (N.child C.p i q v a) := by
  cases p with
  | none => exact Pick.SimpleBound.section h (N.section_of_parent C.p i)
  | some A => exact Vector.Enumeration.Guide.Good.child h C i q v a

variable [Finite F] {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
    (e : Basis (Fin k) (ZMod c) F) (hl : 0 < ℓ) (hs : N.degree ≤ s)
    (hg : Valid p N) (hn : N.degree ≤ 2^(ℓ+height s))

include e hl hs hg hn in
theorem limit :
    (rule p).requests (Operations.ofFieldBasis P e) e (Nat.add_pos_left hl _) ⟨N,hn⟩ ≤ bound p := by
  cases p with
  | none => exact (effective_local_transport e N hl hs hg).2.2
  | some A => exact A.requests _ e _ hg hn

end Policy
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local
