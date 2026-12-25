module

public import GIReduce.Auxiliary.SingleExponential.Operators.Slices
public import GITheory.Auxiliary.SingleExponential.Operators.Relaxation
public import GITheory.Auxiliary.SingleExponential.Operators.Orientation

@[expose] public section

/-!
# Six probes for moving centers

Omit one of the three supported derived groups, in each direction.
If all six succeed without reducing the algebra, the orbit of every
source under the stabilizer is small. We can then work directly on
these orbits, even when the full operator image is large.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Centers

open Recursion Equiv
open scoped commutatorElement

variable {G X : Type} [Group G] [Fintype X] {s : ℕ}
    (p : Parts G s (Fin 3)) {H : Subgroup G}
    {K C V : Type} [Field K] [Finite K] [Ring C] [Algebra K C] [Finite C]
    [AddCommGroup V] [Module K V]
    {B : Coefficients K H C} (P : Anchor B V)

def probe (rev : Bool) (i : Fin 3) :=
  P.projected (field_kernel p H {i} B.σ) rev

variable {u : ℕ} {ρ : RightAction G (Fin u)} (A : Chart ρ H)
    (o : Fin u) (x y : Fin u → V)

def flat {P : Anchor B V} (Q : Question P) :=
  A.joint Q x y = Set.univ ∧ Q.D (x o) = ⊤

open Classical in
def seek (rev : Bool) :=
  (List.finRange 3).find? fun i => decide (¬ flat A o x y (probe p P rev i))

theorem found {rev : Bool} {i : Fin 3} (h : seek p P A o x y rev = some i) :
    ¬ flat A o x y (probe p P rev i) := by
  classical
  unfold seek at h
  simpa using List.find?_some h

theorem skipped {rev : Bool} (h : seek p P A o x y rev = none) (i : Fin 3) (j : Fin u) :
    (probe p P rev i).Free (x j) := by
  classical
  let Q := probe p P rev i
  unfold seek at h
  have e : flat A o x y Q := by
    simpa using List.find?_eq_none.mp h i (List.mem_finRange i)
  exact Q.free (A.source Q x y e.1 j j)
    (by_contra fun ne => A.proper Q x y e.1 ne o e.2)

variable (r : seek p P A o x y false = none) (l : seek p P A o x y true = none)
include r l

theorem fixed (i : Fin 3) (j : Fin u) :
    ⁅side p H {i},side p H {i}⁆ ≤ P.ρ.action.stabilizer (x j) := by
  let a := i + 1
  let b := i + 2
  have disj : Disjoint {a} ({b} : Finset (Fin 3)) ∧
      Disjoint {i} ({a} : Finset (Fin 3)) ∧ Disjoint {i} ({b} : Finset (Fin 3)) := by
    fin_cases i <;> decide
  exact P.fixed_derived (field_kernel p H {b} B.σ) (field_kernel p H {a} B.σ)
    (field_kernel p H {i} B.σ) (cross p H disj.1) (cross p H disj.2.2) (cross p H disj.2.1)
    (skipped p P A o x y r b j) (skipped p P A o x y l a j)

theorem direct_index [Finite G] (π : G →* Perm X) (inj : Function.Injective π) (j : Fin u) :
    (P.ρ.action.stabilizer (x j)).index ≤ (2 ^ (4 * Fintype.card X) * H.index)^3 := by
  simpa only [Fintype.card_fin] using
    all_index p H π _ inj (fun i => fixed p P A o x y r l i j)

end GI.Auxiliary.SingleExponential.Operators.Centers
