module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Inherited

@[expose] public section

/-!
# The ordered coefficient basis and point vectors in a child packet
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {u : α → Hit}

namespace Ready

variable (h : Ready Γ u)
include h
variable (op : UnitRAM.Serves) (budget : Budget) (q : ∀ i, (u i).b.taskType)
    (hq : Word Γ (fun i => (u i).b.taskWord (q i)))
include op budget hq


theorem coeffRows : Word Γ (fun i => Elimination.rows (u i).b.cols.tests
    ((u i).b.retainedRows (q i).1)) :=
  h.surface.canonical op h.faithful budget (fun i => (q i).1) (Budget.read hq).1

theorem dimension : Num Γ (fun i => ((u i).child (q i)).N.m) :=
  Elimination.count (cs := fun i => (u i).b.cols.tests)
    (xs := fun i => (u i).b.retainedRows (q i).1) (coeffRows h op budget q hq)

omit budget in
theorem source : Word Γ (fun i => ((u i).child (q i)).row ((u i).child (q i)).N.x) :=
  h.surface.contract (fun i => ((u i).b.motion (q i).2).unop (u i).b.source)
    (h.surface.liftAt op h.faithful (fun i => (q i).2) (Budget.read hq).2
      (fun i => (u i).b.source) h.surface.visible.seen.source)

omit budget hq in
theorem aligned : Word Γ (fun i => ((u i).child (q i)).row ((u i).child (q i)).N.y) :=
  h.surface.contract (fun i => (u i).target) (Ready.target h op)

theorem coeffAt (r : ∀ i, Fin ((u i).child (q i)).N.m)
    (s : ∀ i, Fin ((u i).child (q i)).N.n)
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => ((u i).child (q i)).row (((u i).child (q i)).coefficient (r i) (s i))) := by
  have n := Nonunit.basis_width (fun i => (u i).b.slotBasis) (h.surface.k.mul h.surface.k)
  have w := Elimination.row_at (cs := fun i => (u i).b.cols.tests)
    (xs := fun i => (u i).b.retainedRows (q i).1) (i := r) n (coeffRows h op budget q hq) hr
  have a := h.surface.eval (fun i => ((u i).b.retainedRows (q i).1).get (r i)) w
    (fun i => (u i).b.subBasis (s i)) (h.surface.atBasis s hs)
  exact a.congr fun i => congrArg ((u i).child (q i)).row
    ((u i).coefficient_eq (q i) (r i) (s i)).symm

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

