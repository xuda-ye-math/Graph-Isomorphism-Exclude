module

public import GITheory.FPT.Classification
public import Maroti.Assembly.Classification

@[expose] public section

/-!
# Pointwise classification and the two catalogues

The group in the application acts on a finite ordinal, so both statements
are specialized to universe zero. We require coverage of simple groups.
There is no uniqueness or simplicity assertion about arbitrary parameters.
-/

namespace GI.Equivalence

open Simple
open _root_.CFSG.Blueprint _root_.CFSG.RankThree.PartOne.TCB

/-- The disjunction in the graph theorem for one group, in the original order. -/
def Listed (T : Type) [Group T] : Prop :=
  (∃ p : ℕ, p.Prime ∧ Nonempty (T ≃* Multiplicative (ZMod p))) ∨
  (∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))) ∨
  ClassicalFamily T ∨
  SuzukiFamily.{0,0} T ∨ SmallRee.{0,0} T ∨ LargeRee.{0,0} T ∨
  SplitExceptional.{0,0} T ∨ DiagramExceptional.{0,0} T ∨
  (∃ i : TauCeti.SporadicName, Nonempty (T ≃* i.Group))

theorem cfsg_iff_listed :
    GI.CFSG ↔ ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], Listed T :=
  Iff.rfl

/-- Use AxiomMath's conversion of each Tau Ceti index, including small parameters. -/
theorem catalog (h : TauCeti.ClassificationStatement.{0})
    (T : Type) [Group T] [Finite T] [IsSimpleGroup T] : Catalog T := by
  obtain ⟨i, hi⟩ := TauCeti.classificationStatement_iff.mp h T
  exact catalogBridgeFor_all i T hi

variable {T : Type} [Group T]

/-- The same index provides the local presentation, including the Monster case. -/
theorem sporadic (h : NativeSporadic.SporadicRep T) :
    ∃ i : TauCeti.SporadicName, Nonempty (T ≃* i.Group) := by
  obtain ⟨i, ⟨e⟩⟩ := h
  obtain ⟨f⟩ := nonempty_carrier_mulEquiv_group i
  exact ⟨i, ⟨e.trans f⟩⟩

/-- The matrix arguments may assume perfectness. A simple group with
trivial commutator already occurs in the prime cyclic branch. -/
theorem cyclic_or_perfect (T : Type) [Group T] [IsSimpleGroup T] :
    (∃ p : ℕ, p.Prime ∧ Nonempty (T ≃* Multiplicative (ZMod p))) ∨ Group.IsPerfect T := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator T) with h | h
  · have hc := (commutator_eq_bot_iff T).mp h
    let _ : CommGroup T := { ‹Group T› with mul_comm := isMulCommutative_iff.mp hc }
    exact Or.inl ⟨Nat.card T, IsSimpleGroup.prime_card,
      ⟨(zmodCyclicMulEquiv IsSimpleGroup.isCyclic).symm⟩⟩
  · exact Or.inr ⟨h⟩

end GI.Equivalence
