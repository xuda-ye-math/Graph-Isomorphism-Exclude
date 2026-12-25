module

public import Isomorphism.SingleExponential.Auxiliary.Layers.Cut
public import Isomorphism.SingleExponential.Auxiliary.History.Descend
public import Isomorphism.SingleExponential.Auxiliary.History.Record
public import Isomorphism.SingleExponential.Auxiliary.Radical.Adjusted

@[expose] public section

/-!
# Removing nonsemisimple initial corrections

The radical test returns the actual rows of a proper obstruction.
They require a right translate by the original identity lift even
when its reduction is not one. Only a semisimple algebra can reach
the continuation.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.Residue GI.Auxiliary.Radical

namespace Equation

variable (k : Equation) (r : k.Ready) (j : ℕ)

abbrev Clear := IsSemisimpleRing (k.stage r j).base

theorem clear (e : ¬ k.obstructed r j) : k.Clear r j := by
  cases he : k.obstruction r j with
  | good b => exact b
  | bad o => exact (e ⟨o,he⟩).elim

def obstacleAt (v : k.claim r (j+1)) (e : k.obstructed r j) :=
  k.cutAt r j (k.originAt r j v) e.choose

end Equation

theorem RecordView.expose_bad {α : Type} {Γ : Formula.Context α} {k : α → Equation}
    {r : ∀ i, (k i).Ready} (h : RecordView Γ k r) {j : α → ℕ} (hj : Num Γ j)
    (v : ∀ i, (k i).claim (r i) (j i+1)) (e : ∀ i, (k i).obstructed (r i) (j i)) :
    Exposed Γ k (fun i => (k i).asCurrent (r i))
      (fun i => (k i).obstacleAt (r i) (j i) (v i) (e i)) := by
  have q := h.originResidue hj v
  exact h.expose hj (fun i => (k i).originAt (r i) (j i) (v i)) q
    (fun i => (e i).choose) (fun i => (e i).choose_spec)

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite

abbrev CleanLayer (c : ℕ) := ∀ (w : Site) (_ : Displayed w.x) (t : w.Prepared) (r : t.Ready)
  (j : ℕ), j < t.initialRank → t.equation.claim r (j+1) → t.equation.Clear r j →
    t.equation.HigherTest r (t.Decision r c) j

namespace CleanLayer

variable {c : ℕ} (a : CleanLayer c)

open scoped Classical in
def run (w : Site) (d : Displayed w.x) (t : w.Prepared) (r : t.Ready) (j : ℕ)
    (hj : j < t.initialRank) (v : t.equation.claim r (j+1)) :
    t.equation.HigherTest r (t.Decision r c) j :=
  if e : t.equation.obstructed r j then .stop (.inr (t.equation.obstacleAt r j v e).result)
  else a w d t r j hj v (t.equation.clear r j e)

theorem fail (w : Site) (d : Displayed w.x) (t : w.Prepared) (r : t.Ready) (j : ℕ)
    (hj : j < t.initialRank) (v : t.equation.claim r (j+1))
    (e : t.equation.obstructed r j) :
    a.run w d t r j hj v = .stop (.inr (t.equation.obstacleAt r j v e).result) := by
  unfold run
  exact dite_eq_left e

theorem proceed (w : Site) (d : Displayed w.x) (t : w.Prepared) (r : t.Ready) (j : ℕ)
    (hj : j < t.initialRank) (v : t.equation.claim r (j+1))
    (e : ¬ t.equation.obstructed r j) :
    a.run w d t r j hj v = a w d t r j hj v (t.equation.clear r j e) := by
  unfold run
  exact dite_eq_right e

def Renders : Prop :=
  ∀ {α : Type} {Γ : Context α} {f : Components.entries.Steps c}
    {w : α → Site} {d : ∀ i, Displayed (w i).x} {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready},
    AtRecord f Γ w d t r → ∀ {j : α → ℕ}, Num Γ j →
    ∀ (h : ∀ i, j i < (t i).initialRank)
      (v : ∀ i, (t i).equation.claim (r i) (j i+1))
      (b : ∀ i, (t i).equation.Clear (r i) (j i)),
    Report f Γ w t r (fun i => a (w i) (d i) (t i) (r i) (j i) (h i) (v i) (b i))

theorem report (runOK : a.Renders)
    {α : Type} {Γ : Context α} {f : Components.entries.Steps c} {w : α → Site}
    {d : ∀ i, Displayed (w i).x} {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}
    (h : AtRecord f Γ w d t r) {j : α → ℕ} (hj : Num Γ j)
    (lt : ∀ i, j i < (t i).initialRank) (v : ∀ i, (t i).equation.claim (r i) (j i+1)) :
    Report f Γ w t r (fun i => a.run (w i) (d i) (t i) (r i) (j i) (lt i) (v i)) := by
  let p i := (t i).equation.obstructed (r i) (j i)
  apply Report.branch p (h.recordView.bad hj)
  · let g := @Subtype.val α p
    have block := h.reindex g
    have b := block.recordView
    let o (i : Subtype p) := (t i.val).equation.obstacleAt (r i.val) (j i.val) (v i.val) i.property
    have shown := b.expose_bad (hj.reindex g) (fun i => v i.val) (fun i => i.property)
    refine Report.stop (fun i => .inr (o i).result) ?_
      (fun _ e => block.visible.dispatch_cut _ block.packet o shown f e)
    intro i
    exact a.fail _ _ _ _ _ _ _ i.property
  · let g := @Subtype.val α (fun i => ¬ p i)
    let b (i : Subtype (fun i => ¬ p i)) :=
      (t i.val).equation.clear (r i.val) (j i.val) i.property
    have u := runOK (h.reindex g) (hj.reindex g) (fun i => lt i.val) (fun i => v i.val) b
    have eq (i : Subtype (fun i => ¬ p i)) :
        a.run (w i.val) (d i.val) (t i.val) (r i.val) (j i.val) (lt i.val) (v i.val) =
        a (w i.val) (d i.val) (t i.val) (r i.val) (j i.val) (lt i.val) (v i.val) (b i) :=
      a.proceed _ _ _ _ _ _ _ i.property
    exact u.transfer (fun i => congrArg Layers.flag (eq i).symm)
      (fun i _ e => (eq i).symm.trans e)

end CleanLayer
end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
