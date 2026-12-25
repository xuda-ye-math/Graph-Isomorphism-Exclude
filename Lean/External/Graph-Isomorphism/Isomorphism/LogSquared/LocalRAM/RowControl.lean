module

public import Isomorphism.LogSquared.LocalRAM.Scatter

@[expose] public section

/-!
# The two row controllers from their visible presentations

The latter controller also needs the relations of each side of the
join. The physical comparison that supplies the first state is
independent of the controller for the following two pullbacks.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

namespace Row

variable {α : Type} {Γ : Formula.Context α} {x : α → Row}

variable {δ : Type} {Λ : Context δ} {y : δ → Job} {e : α → δ}
    (hy : Job.Reads Λ y) (inc : Inclusion Λ Γ e)
    (hd : ∀ i, (x i).u.d = (y (e i)).d)
    (hm : Num Γ (fun i => (x i).u.m))

abbrev ShortBasis (Γ : Context α) (x : α → Row) :=
  Basis Γ (fun i => (x i).small) (fun i => (x i).left) (fun i => (x i).right)

abbrev LongBasis (Γ : Context α) (x : α → Row) :=
  Basis Γ (fun i => (x i).large) (fun i => (x i).longLeft) (fun i => (x i).longRight)

abbrev output (x : Row) (b : Bool) :=
  GI.Quartic.OrdinaryRAM.Regular.Rows.reply (x.u.stage b) x.w

include hy inc hd hm

theorem shortControl (data : ShortBasis Γ x) :
    Controller Γ (fun i => (x i).short) (fun i => (x i).shortCode)
      (fun i => (x i).output false) := by
  refine ⟨fun _ => rfl,fun _ _ => rfl,
    shortFirstMove hy inc hd hm data.left.grouped,
    shortSecondMove hy inc hd hm data.left.grouped data.right.grouped,?_⟩
  intro β f a ha
  exact scatter (data.panel.reindex f) _ ((data.reindex f).early a ha)

theorem longControl (J : ∀ i, (x i).Join) (data : LongBasis Γ x)
    (hl : PermList Γ (fun i => (J i).first.relations.map (x i).longLeft.presented.permutation))
    (hr : PermList Γ (fun i => (J i).second.relations.map (x i).longRight.presented.permutation)) :
    Controller Γ (fun i => (x i).long (J i)) (fun i => (x i).longCode)
      (fun i => (x i).output true) := by
  refine ⟨fun _ => rfl,fun _ _ => rfl,
    longFirstMove hy inc hd hm J data.left hl,
    longSecondMove hy inc hd hm J data.left data.right hr,?_⟩
  intro β f a ha
  exact scatter (data.panel.reindex f) _ ((data.reindex f).late a ha)

end Row

end Bilateral
end GI.LogSquared.Wide.Wire
end
