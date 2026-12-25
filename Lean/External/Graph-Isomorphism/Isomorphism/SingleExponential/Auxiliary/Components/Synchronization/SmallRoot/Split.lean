module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Root
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Radical

@[expose] public section

/-!
# Semisimple and radical children at a failed small root

The children of a small root form a transitive demand, so their algebras
are all semisimple or all have nonzero radical. One observable bit on the
first child decides the case. The semisimple case is left to the operator
tests and the other case to the radical tests.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

variable {c C : ℕ}

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

/-- A procedure for a failed small root with semisimple child algebras. -/
abbrev SmallSemisimple (c C : ℕ) :=
  ∀ {w : Site}, Displayed w.x → ∀ (a : Part w), a.Bounds →
    ∀ {r : Hand} (A : a.q.DemandAt r), A.Linear → A.size ≤ allowance w →
    ∀ S : Tree.SmallRoot A (Fintype.card w.j.X) C, ¬S.Passes a.q.gens →
    (∀ z, IsSemisimpleRing (S.child.rules.K z)) → Reduction.Result a c

/-- A procedure for a failed small root whose child algebras have nonzero radical. -/
abbrev SmallRadical (c C : ℕ) :=
  ∀ {w : Site}, Displayed w.x → ∀ (a : Part w), a.Bounds →
    ∀ {r : Hand} (A : a.q.DemandAt r), A.Linear → A.size ≤ allowance w →
    ∀ S : Tree.SmallRoot A (Fintype.card w.j.X) C, ¬S.Passes a.q.gens →
    Ring.jacobson (S.child.rules.K S.child.first) ≠ ⊥ → Reduction.Result a c

def SmallSemisimple.Renders (k : SmallSemisimple c C) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
      {f : entries.Steps c} (a : ∀ i, Part (w i)) (h : ∀ i, (a i).Bounds)
      {r : Hand} (A : ∀ i, (a i).q.DemandAt r) (lin : ∀ i, (A i).Linear)
      (b : ∀ i, (A i).size ≤ allowance (w i))
      (S : ∀ i, Tree.SmallRoot (A i) (Fintype.card (w i).j.X) C)
      (n : ∀ i, ¬(S i).Passes (a i).q.gens)
      (ss : ∀ i z, IsSemisimpleRing ((S i).child.rules.K z)),
    Input f Γ w d → Listed Γ (fun i => (a i).q) r A →
    CoverRAM.Display Γ (fun i => (a i).q.u) (fun i => (S i).deck) →
    Listed Γ (fun i => (a i).q) r (fun i => (S i).child) →
    Synchronization.Tree.ProjMap Γ (fun i => (S i).proj) →
    Reduction.Delivered f Γ w a
      (fun i => k (d i) (a i) (h i) (A i) (lin i) (b i) (S i) (n i) (ss i))

def SmallRadical.Renders (k : SmallRadical c C) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
      {f : entries.Steps c} (a : ∀ i, Part (w i)) (h : ∀ i, (a i).Bounds)
      {r : Hand} (A : ∀ i, (a i).q.DemandAt r) (lin : ∀ i, (A i).Linear)
      (b : ∀ i, (A i).size ≤ allowance (w i))
      (S : ∀ i, Tree.SmallRoot (A i) (Fintype.card (w i).j.X) C)
      (n : ∀ i, ¬(S i).Passes (a i).q.gens)
      (hr : ∀ i, Ring.jacobson ((S i).child.rules.K (S i).child.first) ≠ ⊥),
    Input f Γ w d → Listed Γ (fun i => (a i).q) r A →
    CoverRAM.Display Γ (fun i => (a i).q.u) (fun i => (S i).deck) →
    Listed Γ (fun i => (a i).q) r (fun i => (S i).child) →
    Synchronization.Tree.ProjMap Γ (fun i => (S i).proj) →
    Reduction.Delivered f Γ w a
      (fun i => k (d i) (a i) (h i) (A i) (lin i) (b i) (S i) (n i) (hr i))

open scoped Classical in
/-- Dispatch a failed small root on the radical of its first child algebra. -/
def SmallFailed.split (kS : SmallSemisimple c C) (kR : SmallRadical c C) : SmallFailed c C :=
  fun d a h _ A lin b S n =>
    if z : Ring.jacobson (S.child.rules.K S.child.first) = ⊥ then
      kS d a h A lin b S n (semisimple_of_jacobson S.child z)
    else kR d a h A lin b S n z

theorem SmallFailed.split_renders {kS : SmallSemisimple c C} {kR : SmallRadical c C}
    (hS : kS.Renders) (hR : kR.Renders) :
    SmallFailed.Renders (SmallFailed.split kS kR) := by
  intro α Γ w d f a h r A lin b S n v u D B P
  let T := fun i => Ring.jacobson ((S i).child.rules.K (S i).child.first) = ⊥
  apply Reduction.Delivered.branch T (GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.firstJacobsonBot B)
  · let g := @Subtype.val α T
    apply (hS (fun i => a (g i)) (fun i => h (g i)) (fun i => A (g i))
      (fun i => lin (g i)) (fun i => b (g i)) (fun i => S (g i)) (fun i => n (g i))
      (fun i => semisimple_of_jacobson (S (g i)).child i.property)
      (v.reindex g) (u.reindex g) (D.weaken (e := g) (Δ := Γ.reindex g) ⟨id,fun _ _ => rfl⟩)
      (B.reindex g) (P.reindex g)).congr
    intro i
    dsimp only [SmallFailed.split]
    rw [dite_eq_left i.property]
  · let g := @Subtype.val α fun i => ¬T i
    apply (hR (fun i => a (g i)) (fun i => h (g i)) (fun i => A (g i))
      (fun i => lin (g i)) (fun i => b (g i)) (fun i => S (g i)) (fun i => n (g i))
      (fun i => i.property)
      (v.reindex g) (u.reindex g) (D.weaken (e := g) (Δ := Γ.reindex g) ⟨id,fun _ _ => rfl⟩)
      (B.reindex g) (P.reindex g)).congr
    intro i
    dsimp only [SmallFailed.split]
    rw [dite_eq_right i.property]

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
