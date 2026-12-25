module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Visit.Bounds
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Decode
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Merge
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Calls

@[expose] public section

/-!
# Replaying the nonadaptive entry grid and its dependent restoration
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

open Local

variable {α : Type} {Γ : Formula.Context α} {x : α → Prime.Job}

theorem shift {y : α → Prime.Job} (r : Rates Γ x) (e : ∀ i, (y i).B = (x i).B) :
    Rates Γ y := by
  change Prime.Counters Γ (fun i => (y i).B)
  rw [show (fun i => (y i).B) = fun i => (x i).B from funext e]
  exact r

theorem actions (op : UnitRAM.Serves) (budget : Budget) (join : Joined)
    (r : Rates Γ x) (valid : ∀ i, Valid (x i)) (a : α → Task)
    (v : ∀ i, Visit (x i) (a i)) (w : Word Γ (fun i => Address.mail (a i))) :
    Actions Γ a Address.mail := by
  choose y same eq hy using fun i => reached (valid i) (v i)
  have eq' : (fun i => (y i).a) = a := funext eq
  subst a
  have rates := shift r same
  have seen := Mail.visible (x := y) (w.congr fun i => Address.code (y i))
    (fun i => (hy i).order) (fun i => (hy i).good) rates (fun i => (hy i).genuine)
  exact ⟨seen.total,entries op budget join seen rates (fun i => (hy i).faithful),
    Outer.merge seen.display seen.exposed,RestoreRAM.restored seen⟩

theorem handles (op : UnitRAM.Serves) (budget : Budget) (join : Joined)
    (r : Rates Γ x) (valid : ∀ i, Valid (x i)) :
    (machine Address.mail).Handles Γ (fun i => (x i).a) := by
  apply Local.handles
  intro β Δ e k he a v w
  exact actions (x := x ∘ e) op budget join (Rates.pull r e k he)
    (fun i => valid (e i)) a v w

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

