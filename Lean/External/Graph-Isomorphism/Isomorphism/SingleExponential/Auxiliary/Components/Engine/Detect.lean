module

public import Isomorphism.SingleExponential.Auxiliary.Components.Engine.Choice
public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.Path

@[expose] public section

/-!
# Dispatching by fullness of the endpoint projections

The endpoint scan is performed on the recalibrated family. A proper
projection gives an explicit transitive demand or rejects a set of
labels by colors. With full projections the path comparison is
responsible for detecting conflicts between occurrences.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

variable {α : Type} {Γ : Context α} {w : α → Site} {c : ℕ} {f : entries.Steps c}
    {d : ∀ i, Displayed (w i).x} {a : ∀ i, Part (w i)}

namespace Part
open Adaptive First.Quartic.Inflation Affine.Mixed
open GI.FiniteAlgebra.Dispatch GI.FiniteAlgebra.Transport

section

variable {w : Site} (a : Part w)

def fromChoice : a.Choice → PathAnswer a.q w.j.dimension
  | .cut x => .cut x
  | .selected r A h => .selected r A h

abbrev Paths := ∀ {w : Site} (a : Part w), a.Bounds → a.q.full → PathAnswer a.q w.j.dimension

open scoped Classical in
def detect (p : Paths) (S : SmallTable.Solver) (h : a.Bounds) : PathAnswer a.q w.j.dimension :=
  let : Finite w.j.charged.G := w.j.charged.D.finite
  if u : a.q.full then p a h u
  else a.fromChoice (a.q.select u h.individual (h.capacity a) S)

end

def Paths.Renders (p : Paths) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site}
    (a : ∀ i, Part (w i)) (h : ∀ i, (a i).Bounds) (u : ∀ i, (a i).q.full),
    Known Γ (fun i => (a i).q) → Num Γ (fun i => 2^(w i).j.degree) →
    PathAnswer.Physical Γ (fun i => (a i).q) (fun i => p (a i) (h i) (u i))

theorem converted {z : ∀ i, (a i).Choice}
    (h : Dispatched Γ (fun i => (a i).q) z) :
    PathAnswer.Physical Γ (fun i => (a i).q) (fun i => (a i).fromChoice (z i)) := by
  intro Q split stop select _ _
  apply h Q split
  · intro β g x e hx
    exact stop g x (fun i => congrArg (a (g i)).fromChoice (e i)) hx
  · intro β g r A h e hv
    exact select g r A h (fun i => congrArg (a (g i)).fromChoice (e i)) hv

theorem detected (p : Paths) (hp : p.Renders) (S : SmallTable.Solver)
    (h : ∀ i, (a i).Bounds)
    (u : Known Γ (fun i => (a i).q)) (hb : Num Γ (fun i => 2^(w i).j.degree)) :
    PathAnswer.Physical Γ (fun i => (a i).q)
      (fun i => (a i).detect p S (h i)) := by
  let P := fun i => (a i).q.full
  apply PathAnswer.Physical.branch P u.toView.full
  · let e := @Subtype.val α P
    have k := hp (fun i => a (e i)) (fun i => h (e i)) (fun i => i.property)
      (u.reindex e) (hb.reindex e)
    apply k.congr
    intro i
    simp only [detect]
    exact (dite_eq_left i.property).symm
  · let e := @Subtype.val α fun i => ¬P i
    let : ∀ i, Finite (w i).j.charged.G := fun i => (w i).j.charged.D.finite
    have k := (u.reindex e).select S (hb.reindex e)
      (fun i => i.property) (fun i => (h (e i)).individual)
      (fun i => (h (e i)).capacity (a (e i)))
    apply (converted (a := fun i => a (e i)) k).congr
    intro i
    simp only [detect]
    rw [dite_eq_right (show ¬(a i.val).q.full from i.property)]

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
