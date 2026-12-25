module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Arrival
public import GITheory.Group.Sift.Orbit

@[expose] public section

/-!
# Finding the first discrepancy

At a fixed pair of endpoints compare the algebra maps, the source
weights on the signed generators and the final identity weights.
The product law extends these finitely many tests to all labels.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

namespace Network

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (N : Network F G I C) {i j k l : I} {g h : G}

namespace Guide

open GI.Sift

variable {N : Network F G I C} {n : ℕ} {i j k : I} {g h : G} (D : N.Guide)

def Uniform (n : ℕ) (i j : I) := ∀ a b : N.Arrival n i j, (D.arc a).map = (D.arc b).map

def Equal (n : ℕ) (t : Bool) (g : G) := ∀ ⦃i j⦄ (a b : N.Arrival n i j),
  (D.arc a).cost t g = (D.arc b).cost t g

def Test (l : List G) (n : ℕ) := (∀ i j, D.Uniform n i j) ∧
  D.Equal n true 1 ∧ ∀ g ∈ letters l, D.Equal n false g

variable (c : N.Coherent n) (same : ∀ i j, D.Uniform n i j)
include same

theorem equal_one : D.Equal n false 1 := by
  intro i j a b
  have e := (D.one a).trans (D.one b).symm
  rw [Arc.out,Arc.out,same _ _ a b] at e
  exact mul_left_cancel e

include c in
theorem equal_mul {t : Bool} (p : D.Equal n false g) (q : D.Equal n t h) :
    D.Equal n t (g*h) := by
  intro i j a b
  have e := (D.law c a g).weight t h
  rw [same _ _ a b,p a b,q (a.shift g) (b.shift g),← (D.law c b g).weight t h] at e
  exact mul_left_cancel e

omit same
include c

theorem coherent_step {l : List G} (top : listGroup l = ⊤) (t : D.Test l n) :
    N.Coherent (n+1) := by
  have src (g : G) : D.Equal n false g :=
    word_induction (show g ∈ listGroup l by rw [top]; trivial) (D.equal_one t.1)
      (fun _ _ a ha prev => D.equal_mul c t.1 prev (t.2.2 a ha))
  have all (d : Bool) (g : G) : D.Equal n d g := by
    cases d
    · exact src _
    simpa only [mul_one] using D.equal_mul c t.1 (src g) t.2.1
  intro i j p q hp hq
  obtain ⟨a,ea⟩ := D.covers c p hp
  obtain ⟨b,eb⟩ := D.covers c q hq
  rw [← ea,← eb]
  apply Arc.ext (t.1 _ _ a b)
  intro d g
  rw [Arc.out_one,Arc.out_one,all d g a b]

omit c in
theorem coherent_of_before {l : List G} (top : listGroup l = ⊤)
    (h : ∀ k < n, D.Test l k) : N.Coherent n := by
  induction n with
  | zero => exact N.coherent_zero
  | succ n ih =>
    exact D.coherent_step (ih fun _ e => h _ (Nat.lt_succ_of_lt e)) top (h _ (Nat.lt_succ_self _))

omit c
variable [Fintype I] (l : List G) (top : listGroup l = ⊤) (bad : N.solutions true ≠ Set.univ)

include bad top

theorem discrepancy : ∃ n, n < Fintype.card I ∧ ¬D.Test l n := by
  by_contra! h
  exact bad (complete (D.coherent_of_before top h) true)

open Classical in
def stage : Fin (Fintype.card I) :=
  ⟨Nat.find (D.discrepancy l top bad),(Nat.find_spec (D.discrepancy l top bad)).1⟩

theorem failed : ¬D.Test l (D.stage l top bad) := by
  classical
  exact (Nat.find_spec (D.discrepancy l top bad)).2

theorem before (k : ℕ) (h : k < (D.stage l top bad).val) : D.Test l k := by
  classical
  exact by_contra fun e => Nat.find_min (D.discrepancy l top bad) h
    ⟨h.trans (D.stage l top bad).isLt,e⟩

theorem previous : N.Coherent (D.stage l top bad) :=
  D.coherent_of_before top (D.before l top bad)

end Guide
end Network
end GI.Auxiliary.SingleExponential.Operators.Paths
