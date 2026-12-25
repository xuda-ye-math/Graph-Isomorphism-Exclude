module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Passes

@[expose] public section

/-!
# Exact sparse traces without requests at erased indices
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open Layers GI.RAM.First.Quartic.LabelScheme

theorem silent {α : Type} {Γ : Formula.Context α} {l : α → Script} {u : α → Bits}
    {P : α → Prop} [∀ i, Decidable (P i)] (hp : Num Γ (fun i => bit (P i)))
    (h : Plays Γ l u) :
    Plays Γ (fun i => if P i then [] else l i) (fun i => if P i then [false] else u i) := by
  apply Plays.ifTest hp
  · intro β e he
    exact (Plays.done (Word.bit (Γ.reindex e) false)).congr
      (fun i => (ite_eq_left (he i)).symm) (fun i => (ite_eq_left (he i)).symm)
  · intro β e he
    exact (h.reindex e).congr
      (fun i => (ite_eq_right (he i)).symm) (fun i => (ite_eq_right (he i)).symm)

theorem labelEqBit {α : Type} {Γ : Formula.Context α} {u : α → Source}
    (a b : ∀ i, (u i).Label)
    (ha : Num Γ (fun i => ((u i).number (a i)).val))
    (hb : Num Γ (fun i => ((u i).number (b i)).val)) :
    Num Γ (fun i => bit (a i = b i)) := by
  apply (bit_eq_num ha hb).congr
  intro i
  rw [Fin.val_inj,(u i).number.injective.eq_iff]

namespace Seen

variable {α : Type} {Γ : Formula.Context α} {u : α → Origin}
    (h : Seen Γ u) (d : ∀ i, Delivery (u i).toSource)

include h

theorem playRow :
    Plays Γ (fun i => (u i).firstLog (d i))
      (fun i => (u i).rowPacket ((u i).firstRow (d i))) := by
  apply Framed.labels (u := fun i => (u i).toSource)
    (fun i => (u i).script (d i) (u i).base) (fun i => (u i).firstRow (d i)) h.data.count
  intro β Δ e r he j hj
  have v := h.pull e r he
  exact v.playCell (fun i => d (e i)) _ _ v.data.anchor (v.data.projection j hj)

theorem playPadded (b : ∀ i, (u i).Label)
    (hb : Num Γ (fun i => ((u i).number (b i)).val))
    (x y : ∀ i, (u i).Index) (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) :
    Plays Γ (fun i => (u i).padScript (d i) (b i) ((u i).roster.get (x i))
      ((u i).roster.get (y i))) (fun i => Jobs.vectorReply (u i).N
        ((u i).pad (d i) (b i) ((u i).roster.get (x i)) ((u i).roster.get (y i)))) := by
  let j := fun i => (u i).roster.get (x i)
  let k := fun i => (u i).roster.get (y i)
  have hj := h.data.projection x hx
  have hk := h.data.projection y hy
  have row := labelEqBit (u := fun i => (u i).toSource) j (fun i => (u i).base)
    (h.data.index j hj) (h.data.index _ h.data.anchor)
  have col := labelEqBit (u := fun i => (u i).toSource) k b (h.data.index k hk) hb
  apply (silent row (silent col (h.playCell d j k hj hk))).congr (fun _ => rfl)
  intro i
  dsimp only [Origin.pad,Padded.frame,j,k]
  split
  · rfl
  · split <;> rfl

theorem playFrame (b : ∀ i, (u i).Label)
    (hb : Num Γ (fun i => ((u i).number (b i)).val)) :
    Plays Γ (fun i => (u i).secondLog (d i) (b i))
      (fun i => (u i).matrix ((u i).pad (d i) (b i))) := by
  apply Framed.grid (u := fun i => (u i).toSource)
    (fun i => (u i).padScript (d i) (b i)) (fun i => (u i).pad (d i) (b i)) h.data.count
  intro β Δ e r he j k hj hk
  exact (h.pull e r he).playPadded (fun i => d (e i)) (fun i => b (e i))
    (hb.pull e r he) j k hj hk

end Seen

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
