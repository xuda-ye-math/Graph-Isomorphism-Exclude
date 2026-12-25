module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Pencils
public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.FreshPart

@[expose] public section

/-!
# Failed list tests as fewer-letter batches

A failed list test is answered by one batch of comparisons on fewer letters
whose replies are combined into a non-full restriction. The requests and the
continuation are the only remaining data. Their count and dimensions are
fields of the batch.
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

/-- A batch of fewer-letter requests with its continuation at a part. -/
structure FreshBoard {w : Site} (a : Part w) (c : ℕ) where
  requests : FreshRequests w c
  finish : requests.Replies → Nonfull a.q.goal

namespace FreshBoard

variable {w : Site} {a : Part w} (b : FreshBoard a c)

/-- The batch of the board. -/
abbrev fresh : w.Fresh c := b.requests.fresh a b.finish

/-- The result issuing the batch of the board. -/
def result : Reduction.Result a c := .task (b.requests.task a b.finish)

end FreshBoard

/-- The physical contract of a family of boards. -/
structure FreshBoard.Visible {α : Type} (Γ : Context α) {w : α → Site} {a : ∀ i, Part (w i)}
    (b : ∀ i, FreshBoard (a i) c) : Prop where
  inputs : Site.Fresh.Inputs Γ (fun i => (b i).fresh)
  back : ∀ {β : Type} (e : β → α) (r : ∀ i, (b (e i)).requests.Replies),
    Site.Fresh.Returned (Γ.reindex e) (fun i => (b (e i)).fresh) r →
    Word (Γ.reindex e) (fun i => Solvable.reply (a (e i)).q.u ((b (e i)).finish (r i)).answer)

theorem FreshBoard.delivered {α : Type} {Γ : Context α} {w : α → Site}
    {d : ∀ i, Displayed (w i).x} {f : entries.Steps c} {a : ∀ i, Part (w i)}
    {b : ∀ i, FreshBoard (a i) c} (v : Site.Input f Γ w d) (h : FreshBoard.Visible Γ b) :
    Reduction.Delivered f Γ w a (fun i => (b i).result) :=
  Reduction.Delivered.task _ (fun _ => rfl)
    (FreshRequests.handles a (fun i => (b i).requests) (fun i => (b i).finish) v h.inputs h.back)

variable {T : SideList}

/-- The table of a failed test on the blocks. -/
abbrev BlockTable (T : SideList) (c C : ℕ) :=
  ∀ {w : Site} {r : Hand} (x : RadicalCase C w r), ¬x.BlockPass T → FreshBoard x.a c

/-- The table of a failed test at the centers. -/
abbrev CenterTable (T : SideList) (c C : ℕ) :=
  ∀ {w : Site} {r : Hand} (x : RadicalCase C w r) (s : x.BlockPass T)
    (z : ¬x.BlockSimple s), ¬x.CenterPass s z → FreshBoard x.a c

def BlockTable.Renders (k : BlockTable T c C) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {f : entries.Steps c} {r : Hand}
      (x : ∀ i, RadicalCase C (w i) r) (n : ∀ i, ¬(x i).BlockPass T),
    RadicalCase.Shown f Γ x → FreshBoard.Visible Γ (fun i => k (x i) (n i))

def CenterTable.Renders (k : CenterTable T c C) : Prop :=
  ∀ {α : Type} {Γ : Context α} {w : α → Site} {f : entries.Steps c} {r : Hand}
      (x : ∀ i, RadicalCase C (w i) r) (s : ∀ i, (x i).BlockPass T)
      (z : ∀ i, ¬(x i).BlockSimple (s i)) (n : ∀ i, ¬(x i).CenterPass (s i) (z i)),
    RadicalCase.Shown f Γ x → FreshBoard.Visible Γ (fun i => k (x i) (s i) (z i) (n i))

/-- The procedure for a failed test on the blocks. -/
def BlockTable.failed (k : BlockTable T c C) : BlockFailed T c C :=
  fun x n => (k x n).result

theorem BlockTable.failed_renders {k : BlockTable T c C} (hk : k.Renders) :
    BlockFailed.Renders k.failed :=
  fun x n h => FreshBoard.delivered h.input (hk x n h)

/-- The procedure for a failed test at the centers. -/
def CenterTable.failed (k : CenterTable T c C) : CenterFailed T c C :=
  fun x s z n => (k x s z n).result

theorem CenterTable.failed_renders {k : CenterTable T c C} (hk : k.Renders) :
    CenterFailed.Renders k.failed :=
  fun x s z n h => FreshBoard.delivered h.input (hk x s z n h)

/-- The procedure for a failed small root from the pencils and the two tables. -/
def SmallFailed.tabled (k : Pencils c C) (t₁ : BlockTable firstSides c C)
    (t₃ : CenterTable firstSides c C) : SmallFailed c C :=
  SmallFailed.assembled k t₁.failed t₃.failed

theorem SmallFailed.tabled_renders {k : Pencils c C} {t₁ : BlockTable firstSides c C}
    {t₃ : CenterTable firstSides c C} (hk : k.Renders) (h₁ : t₁.Renders) (h₃ : t₃.Renders) :
    SmallFailed.Renders (SmallFailed.tabled k t₁ t₃) :=
  SmallFailed.assembled_renders hk (BlockTable.failed_renders h₁) (CenterTable.failed_renders h₃)

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
