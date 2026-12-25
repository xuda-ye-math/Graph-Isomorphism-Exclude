module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Step
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Independent

@[expose] public section

/-!
# The full selection trace of a computed packing

The packing by itself stores costs and a permutation quotient. A trace
retains its construction. In this centralizer recursion all perfect
steps contribute every factor, including steps without retained letters.
The remaining slots are exactly the abelian steps.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {a R : ℕ}

inductive SelectionTrace : {K : N.NormalNode} → N.Packing K a R → SlotFamily N → ℕ → Prop
  | finish [Nontrivial N.V] {K : N.NormalNode} (he : IsField (N.action.intertwiners ⊤))
      (h : K.group ≤ N.Scalars) :
      SelectionTrace (Packing.finish (K := K) he h) (SlotFamily.empty N) 0
  | prepend [Nontrivial N.V] [DecidableEq P] {K : N.NormalNode}
      (he : IsField (N.action.intertwiners ⊤)) (hs : N.action.Simple)
      (A : N.Advance K a R) (B : N.Packing A.next a R)
      {S T : SlotFamily N} {b c : ℕ}
      (s : StepSelection A S b) (t : SelectionTrace B T c) :
      SelectionTrace (Packing.prepend he hs A B) (S.append T) (b+c)

variable {K : N.NormalNode} {B : N.Packing K a R}

theorem SelectionTrace.summary {S : SlotFamily N} {b : ℕ} (s : SelectionTrace B S b) :
    S.Commutes ∧ (∀ i, S.U i ≤ K.group) ∧
      B.kept ≤ Fintype.card S.I ∧ Fintype.card S.I + b = B.slots := by
  induction s with
  | finish he h =>
    refine ⟨fun i => Empty.elim i,fun i => Empty.elim i,Nat.zero_le _,?_⟩
    change Fintype.card Empty + 0 = 0
    rw [Fintype.card_empty]
  | @prepend instV instP K he hs A B S T b c s t ih =>
    obtain ⟨ha,hu,hk,hn⟩ := s.summary
    obtain ⟨hb,hv,hl,hm⟩ := ih
    refine ⟨S.append_commutes T ha hb ?_,?_,?_,?_⟩
    · intro i j g hg k hk'
      exact (A.quotient.centralizes K k (hv j hk') g (hu i hg)).symm
    · rintro (i|i)
      · exact (hu i).trans A.below
      · exact (hv i).trans A.smaller
    · rw [SlotFamily.card_append]
      exact Nat.add_le_add hk hl
    · rw [SlotFamily.card_append,add_add_add_comm,hn,hm]
      rfl

/-- A successful packing carries a checkable history of its selected slots. -/
structure Selection (B : N.Packing K a R) where
  family : SlotFamily N
  abelian : ℕ
  trace : SelectionTrace B family abelian

namespace Selection

variable (s : Selection B)

theorem commute : s.family.Commutes := s.trace.summary.1

theorem below (i : s.family.I) : s.family.U i ≤ K.group := s.trace.summary.2.1 i

theorem kept : B.kept ≤ Fintype.card s.family.I := s.trace.summary.2.2.1

theorem accounting : Fintype.card s.family.I + s.abelian = B.slots :=
  s.trace.summary.2.2.2

theorem slots : Fintype.card s.family.I ≤ B.slots :=
  (Nat.le_add_right _ _).trans s.accounting.le

theorem independent : Nonempty (Source.Independent N.action s.family.T) :=
  s.family.independent s.commute

end Selection
end GI.Vector.Affine.Frame
