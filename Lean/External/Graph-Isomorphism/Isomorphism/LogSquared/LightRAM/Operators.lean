module

public import Isomorphism.LogSquared.LightRAM.ReadFrame
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Block

@[expose] public section

/-! # Compute the exact operator at any descendant from an original action query -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.RAM.Quartic GI.Faithful
open Mixed.Replay (wrap receipts)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}


theorem Wire.suffix (h : Wire Γ x) (g : ∀ i, (x i).N.A.ambient)
    (hg : Scan.Table Γ (fun i => (x i).amb (g i))) :
    Scan.Table Γ (fun i => (x i).tailAction (g i)) :=
  EqualizerRAM.Slots.suffix (p := fun i => GI.Position.Equalizer.Ordered.outer (x i).N.A.action
    (x i).N.R.positionsDomain (g i)) h.degree h.width hg

def OnTail (Γ : Context α) (r : α → Job) :=
  ∀ (g : ∀ i, (r i).N.A.ambient) (y : ∀ i, (r i).N.V),
    Scan.Table Γ (fun i => (r i).tailAction (g i)) →
    Word Γ (fun i => (r i).atRoot (y i)) →
      Word Γ (fun i => (r i).atRoot ((r i).N.D.action.act (g i) (y i)))

def CanAct (Γ : Context α) (x : α → Job) :=
  ∀ (g : ∀ i, (x i).N.A.ambient) (y : ∀ i, (x i).N.V),
    Scan.Table Γ (fun i => (x i).amb (g i)) →
    Word Γ (fun i => (x i).vector (y i)) →
      Word Γ (fun i => (x i).vector ((x i).N.D.action.act (g i) (y i)))

variable {r : α → Job}

theorem restrictAction (field : Nonunit.Visible Γ (fun i => (r i).B.e))
    (d : Num Γ (fun i => (r i).dim)) (root : OnTail Γ r)
    (link : ∀ i, (r i).From (x i)) (h : Wire Γ x) : CanAct Γ x := by
  choose z f eq inj good using link
  have he := funext eq
  subst x
  intro g y hg hy
  choose u hu hv using fun i => good i (g i)
  choose w hw ha using fun i => hv i (y i)
  have table := h.suffix g hg
  have up := h.toRoot field d inj y hy
  have ans := root u w (table.congr fun i =>
    congrArg (Codec.permutation (r i).B.b).put (hu i).symm)
    (up.congr fun i => congrArg (Elimination.row ((r i).probes (r i).dim)) (hw i).symm)
  exact h.fromRoot field d inj _ (ans.congr fun i =>
    congrArg (Elimination.row ((r i).probes (r i).dim)) (ha i))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
