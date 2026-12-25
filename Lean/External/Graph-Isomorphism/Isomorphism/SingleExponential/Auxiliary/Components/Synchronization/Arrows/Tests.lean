module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.DerivedInput
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Sample

@[expose] public section

/-!
# The test space of the derived subgroup in the first corner
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.Derived
open GI.Position.Batches Module Formula First First.Image GI.Faithful
open GI.RAM.Quartic GI.FiniteAlgebra First.Quartic.Inflation BasisRAM Ideals Aggregate

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Fintype X]
    [DecidableEq X] [Ring W] [Algebra (ZMod p) W] [Finite W]
    (q : Comparison p G X W) (d : Hand) (A : q.DemandAt d)

abbrev homeBasis := (q.localBasis d (A.c A.first)).2
abbrev testBasis := (opBasis (q.homeBasis d A) (A.rules.K A.first)).2
abbrev testAction := derivedAction A.rules A.first

abbrev chosen [IsSemisimpleRing (A.rules.K A.first)] (lin : A.Linear) :=
  sample (q.homeBasis d A) (A.rules.K A.first) (lin A.first) (A.rules.proper A.first)
    q.D (smallAction A q.π) (smallFaithful A q.π q.inj) (q.testAction d A)

end Comparison

namespace Listed

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    (h : Listed Γ q d A)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
include h hb

theorem derivedDisplay :
    ∃ l : ∀ i, List (commutator (home (A i))),
      EscapeRAM.Input Γ (fun i => (q i).D) (fun i => smallAction (A i) (q i).π)
        (fun i => (q i).testAction d (A i)) l (fun i => (q i).testBasis d (A i)) := by
  classical
  let u := fun i => (q i).u.comp (home (A i)).subtype
  let hu : ∀ i, Function.Injective (u i) :=
    fun i => (q i).faithful.comp (home (A i)).subtype_injective
  let l := fun i => homeList (A i) (q i).gens (q i).top
  have hl : ∀ i, listGroup (l i) = ⊤ := fun i => homeTop (A i) (q i).gens (q i).top
  have w := Derived.gensWord u hu l h.known.degree h.homeGenerators
  let r := fun i => Arrows.derivedList (u i) (hu i) (l i) (hl i)
  refine ⟨r, h.homeDerived r (fun i => Arrows.derivedList_top _ _ _ _) ?_ hb⟩
  apply w.congr
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Arrows.derivedList_map (u i) (hu i) (l i) (hl i)).symm

theorem testsAtFirst [∀ i, IsSemisimpleRing ((A i).rules.K (A i).first)]
    (lin : ∀ i, (A i).Linear) :
    Subbasis Γ (fun i => (q i).testBasis d (A i))
      (fun i => tests (A i).rules (A i).first ((q i).chosen d (A i) (lin i))) := by
  obtain ⟨l, v⟩ := h.derivedDisplay hb
  have z := h.atRow (fun i => (A i).first) (Num.const Γ 0)
  have a := (h.known.toView.localCorner d (fun i => (A i).c (A i).first) z.center).algebra
  exact Arrows.smallTests (E := fun i => (A i).rules.K (A i).first) a h.homeOperators
    (fun i => lin i (A i).first) (fun i => (A i).rules.proper (A i).first) v

end Listed

end GI.RAM.Auxiliary.SingleExponential.Components
