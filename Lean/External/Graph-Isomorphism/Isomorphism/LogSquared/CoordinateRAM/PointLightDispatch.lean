module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightCompute
public import Isomorphism.LogSquared.CoordinateRAM.PointLockChildren

@[expose] public section

/-! # Use only issued tickets for the light replies of the prefix table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack
open PrefixRead PointBoard.BranchPlan.Reached

variable {x : α → PointBoard} {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {u : ∀ i, Stored (d i)}
    {w : ∀ i, ProductWork (u i)} (s : ∀ i, Setup (w i))

def issued {l : ∀ i, Reached (d i)} (b : ∀ i, (l i).Hit (u i))
    (m : ∀ i, (decks b i).A.Frame) (hm : Fit (decks b) m)
    (j : ∀ i, Option (decks b i).I) (g : ∀ i, (decks b i).G)
    (hg : ∀ i, g i ∈ (decks b i).D.reps (m i) (j i)) (i : α) : LightCall where
  a := x i
  r := r i
  d := d i
  u := u i
  w := w i
  s := s i
  l := l i
  hit := b i
  i := ((m i,j i),g i)
  hi := (b i).requested _ _ _ (hm i) (hg i)

def LightInputs (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ p : ∀ i, Reached (d (e i)), BranchPlan.Visible p Δ →
    ∀ v : ∀ i, (p i).Hit (u (e i)), Aligned v Δ →
    ∀ m, FrameWord Δ (decks v) m → ∀ hm : Fit (decks v) m,
    ∀ j, EligibleMark Δ (decks v) j →
    ∀ g, MoveWord Δ (decks v) g → ∀ hg : ∀ i, g i ∈ (decks v i).D.reps (m i) (j i),
      LightRAM.Root.Data Δ (fun i => (@issued β (x ∘ e) (r ∘ e) (fun z => inferInstanceAs (Fintype (x (e z)).I))
        (fun z => d (e z)) (fun z => u (e z)) (fun z => w (e z)) (fun z => s (e z)) p v m hm j g hg i).root)

theorem children (hc : LightRAM.Choices) (h : LightInputs s Γ) : ReadChildren u Γ := by
  intro β Δ e inc p hp v hv m wm hm j hj g wg hg
  let t := @issued β (x ∘ e) (r ∘ e) (fun z => inferInstanceAs (Fintype (x (e z)).I))
        (fun z => d (e z)) (fun z => u (e z)) (fun z => w (e z)) (fun z => s (e z)) p v m hm j g hg
  exact LightCall.compute (q := t) (h inc p hp v hv m wm hm j hj g wg hg) hc

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
