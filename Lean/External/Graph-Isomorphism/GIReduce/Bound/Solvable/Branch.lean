module

public import GITheory.Bound.Solvable.Site
public import GIReduce.Bound.Layers.Capped

@[expose] public section

/-!
# Certified branches of the elementary-layer equalizer

Each call takes a coset already matched modulo the upper denominator.
A second half is reached only if the first succeeded. The affine
dialogue counts are delayed so that evaluation of the answer does
not require replaying a profile.
-/

namespace GI.Faithful.Layer

open GI.Position GI.Position.Equalizer GI.FiniteAlgebra.Transport

variable {G H S : Type} [Group G] [Group H] [Group S] {q : ℕ}
    (w : S →* Wreath G (Fin q)) (f : G →* H)

structure Checked (rate visits : ℕ) (I : Finset (Fin q)) (a : GeneratorCoset (S × S)) where
  data : Report (S × S)
  exact : answers data.answer = constrained w I a
  bound : data.visits ≤ visits
  audit : Unit → ℕ
  billed : audit () ≤ data.visits * rate

abbrev Solve (rate : ℕ) (I : Finset (Fin q)) :=
  ∀ (a : GeneratorCoset (S × S)), a.solutions ⊆ matched w f → ready w I a →
    Checked w rate (2^(6*I.card)) I a

abbrev AtOne (rate : ℕ) :=
  ∀ (i : Fin q) (a : GeneratorCoset (S × S)), Site w f i a →
    2^a.generators.length ≤ Nat.card (S × S) → Checked w rate 1 {i} a

namespace Checked

variable {w f} {rate n m : ℕ} {I J : Finset (Fin q)}
    {a : GeneratorCoset (S × S)} (r : Checked w rate n I a)

def relax (h : n ≤ m) : Checked w rate m I a :=
  ⟨r.data,r.exact,r.bound.trans h,r.audit,r.billed⟩

def swapInput {b : GeneratorCoset (S × S)} (h : a.solutions = b.solutions) :
    Checked w rate n I b :=
  ⟨r.data,r.exact.trans (by rw [constrained,h]; rfl),r.bound,r.audit,r.billed⟩

def shorten (test : List (S × S) → S × S → Bool) (ok : MembershipSpec test) :
    Checked w rate n I a :=
  ⟨reduce test r.data,(reduce_exact test ok r.data).trans r.exact,r.bound,r.audit,r.billed⟩

theorem solved {b : GeneratorCoset (S × S)} (h : r.data.answer = some b) :
    b.solutions = constrained w I a := by
  have he := r.exact
  rw [h] at he
  exact he

theorem subset {b : GeneratorCoset (S × S)} (h : r.data.answer = some b) :
    b.solutions ⊆ a.solutions := fun _ hx => ((r.solved h).le hx).1

theorem empty_sup (hj : I ⊆ J) (h : r.data.answer = none) :
    (∅ : Set _) = constrained w J a := by
  have he := r.exact
  rw [h] at he
  change (∅ : Set _) = constrained w I a at he
  refine (Set.eq_empty_of_forall_notMem ?_).symm
  rintro x ⟨hx,ha⟩
  exact Set.notMem_empty x (he.ge ⟨hx,(WreathAction.slots w).lock_anti hj ha⟩)

theorem both (hj : I ⊆ J) {b : GeneratorCoset (S × S)} (h : r.data.answer = some b) :
    constrained w (J \ I) b = constrained w J a := by
  ext x
  change x ∈ b.solutions ∧ agrees w (J \ I) x ↔ x ∈ a.solutions ∧ agrees w J x
  have hu := union w (I := I) (J := J \ I) x
  rw [Finset.union_sdiff_of_subset hj] at hu
  rw [r.solved h,hu]
  exact and_assoc

def follow (hj : I ⊆ J) (right : Solve w f rate (J \ I))
    (ha : a.solutions ⊆ matched w f) (hr : ready w (J \ I) a) :
    Checked w rate (n + 2^(6*(J \ I).card)) J a :=
  match h : r.data.answer with
  | none =>
    ⟨⟨none,r.data.visits⟩,r.empty_sup hj h,r.bound.trans (Nat.le_add_right _ _),r.audit,r.billed⟩
  | some b =>
    let hs := r.subset h
    let z := right b (hs.trans ha) (ready_mono w hr hs)
    ⟨⟨z.data.answer,r.data.visits+z.data.visits⟩,z.exact.trans (r.both hj h),
      Nat.add_le_add r.bound z.bound,fun u => r.audit u + z.audit u,by
        change _ + _ ≤ (_ + _) * _
        rw [Nat.add_mul]
        exact Nat.add_le_add r.billed z.billed⟩

end Checked
end GI.Faithful.Layer
