module

public import GITheory.Auxiliary.SingleExponential.Central.Marking
public import GITheory.Auxiliary.SingleExponential.Central.Connect
public import GITheory.Auxiliary.SingleExponential.Central.Passage
public import GITheory.Auxiliary.SingleExponential.Central.Insertion

@[expose] public section

/-!
# The operator family for a transitive linear orbit

The six fixed tests give the identity, projection, adjacency, two terminal
conditions and the insertion arrow. The remaining tests identify the
individual summands using a common permutation domain.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Equiv Slices
open scoped Kronecker

variable {G X I : Type} [Group G] [Fintype X] [DecidableEq X] {π : G →* Perm X}
    {F P D T : Type} [Field F] [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]

abbrev Tests (X : Type) [Fintype X] [DecidableEq X] := Fin 6 ⊕ Marks X

def tests (π : G →* Perm X) : RightAction G (Tests X) where
  act l g := l.map id (fun a => (marks π).act a g)
  act_one := by rintro (_|_) <;> simp
  act_mul := by rintro (_|_) g k <;> simp [RightAction.act_mul]

structure Coupling (R : Marking π I) (F D T : Type) [Field F]
    [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T] where
  n : ℕ
  e : D × T ≃ Fin n
  d : R.K → GL D F
  t : R.K → GL T F
  m : R.K →* GL (D × T) F
  product : ∀ g, m g = Tensor.two (d g,t g)

namespace Coupling

variable {R : Marking π I} (C : Coupling R F D T)

abbrev Main (I P D : Type) := I × (P × D)
abbrev Fiber (P D T : Type) := (P × T) × (D × T)
abbrev Extra (R : Marking π I) (P D T : Type) := R.Z × Fiber P D T
abbrev Total (R : Marking π I) (P D T : Type) := Main I P D ⊕ Extra R P D T

variable [DecidableEq I]

def paint (R : Marking π I) (F P D T : Type) [Field F]
    [DecidableEq P] [DecidableEq D] [DecidableEq T] (l : Marks X) :
    Matrix (Total R P D T) (Total R P D T) F :=
  Slices.join (mark (P × D) (fun i => R.color F l (R.start i))) (mark (Fiber P D T) (R.color F l))

def op (P : Type) [DecidableEq P] :
    Tests X → Matrix (Total R P D T) (Total R P D T) F
  | .inl 0 => 1
  | .inl 1 => Slices.join 1 0
  | .inl 2 => Slices.join 0 (internal I (R.T.weight C.m (P × T)))
  | .inl 3 => Slices.join 0 (target I R.T.finish ((1 : Matrix (P × T) (P × T) F) ⊗ₖ Terminal.gate C.e))
  | .inl 4 => Slices.join 0 (target I R.T.finish ((1 : Matrix (P × T) (P × T) F) ⊗ₖ Terminal.rotate C.e))
  | .inl 5 => send (attach I R.T.start (Insertion.copy F P D T))
  | .inr l => paint R F P D T l

variable [Fintype I] [Fintype P] [DecidableEq P]

def Works (g : G) (A : Matrix (Total R P D T) (Total R P D T) F) : Prop :=
  ∀ l, C.op P l * A = A * C.op P ((tests π).act l g)

omit [DecidableEq I] [Fintype I] in
theorem original_labels (g : G) (i j : I) :
    (∀ l, R.color F l (R.start i) = R.color F ((marks π).act l g) (R.start j)) ↔
      R.ρ.actEquiv g i = j := by
  rw [R.unique]
  simp [Marking.start,Marking.pairs]

theorem painted (g : G) (S : Matrix (Main I P D) (Main I P D) F)
    (V : Matrix (Extra R P D T) (Extra R P D T) F) :
    (∀ l, paint R F P D T l * Slices.join S V = Slices.join S V * paint R F P D T ((marks π).act l g)) ↔
      (∃ A, S = moving (R.ρ.actEquiv g) A) ∧ (∃ B, V = moving (R.pairs.actEquiv g) B) := by
  simp only [paint,parallel,forall_and]
  exact and_congr
    (track (R.ρ.actEquiv g) _ _ (original_labels (R := R) (F := F) g) S)
    (track (R.pairs.actEquiv g) _ _ (R.unique F g) V)

abbrev assemble (R : Marking π I) (g : G)
    (A : I → Matrix (P × D) (P × D) F) (B : R.Z → Matrix (Fiber P D T) (Fiber P D T) F) :=
  Slices.join (moving (R.ρ.actEquiv g) A) (moving (R.pairs.actEquiv g) B)

theorem split {g : G} {S : Matrix (Total R P D T) (Total R P D T) F} (h : C.Works g S) :
    ∃ A B, S = assemble R g A B := by
  obtain ⟨U,V,rfl⟩ := (Slices.project S).mp (h (.inl 1))
  obtain ⟨⟨A,rfl⟩,⟨B,rfl⟩⟩ := (painted g U V).mp (fun l => h (.inr l))
  exact ⟨A,B,rfl⟩

end Coupling
end GI.Auxiliary.SingleExponential.Central
