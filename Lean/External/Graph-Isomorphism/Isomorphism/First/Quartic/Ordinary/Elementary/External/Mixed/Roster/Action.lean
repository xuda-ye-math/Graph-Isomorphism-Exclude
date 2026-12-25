module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Roster.Front
public import Isomorphism.First.Alternative.Short.Number.Sum

@[expose] public section

/-!
# Compiling a displayed motion to its exact two-block permutation

A point (a,b) in the local part moves to the inverse outer image
of a, with its second coordinate multiplied on the right by the
base of the motion at a. Equal colors preserve the local ordering.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α} {x : α → Cell}
variable {g : ∀ i, (x i).Y.ambient}

theorem Access.transfer (h : Access Γ x) {a b : ∀ i, (x i).X}
    {r : ∀ i, (x i).G} (hc : ∀ i, (x i).Y.color (a i) = (x i).Y.color (b i))
    (hr : Entry Γ x a r) : Entry Γ x b r := by
  have eq : (fun i => values (x i) (a i)) = (fun i => values (x i) (b i)) :=
    funext fun i => h.copies i _ _ (hc i)
  unfold Entry
  rw [← eq]
  exact hr

theorem Access.shift (w : Access Γ x) (m : Motion Γ x g)
    (p : ∀ i, (x i).Y.Point) (hp : Known Γ x p) :
    Known Γ x (fun i => (x i).Y.mixedAction.act (p i) (g i)) := by
  obtain ⟨a,b⟩ := unpack (x := x) (p := p) hp
  have moved := w.previous m _ a
  have inc := m.base (here Γ) _ a
  have prod := w.multiply (here Γ) _ a _ _ b inc
  refine pack (x := x) (p := fun i => (x i).Y.mixedAction.act (p i) (g i)) moved ?_
  refine w.transfer (a := fun i => (p i).val.1)
    (b := fun i => (g i).val.outer⁻¹ (p i).val.1) ?_ prod
  intro i
  have e := (x i).Y.color_eq (g i) ((g i).val.outer⁻¹ (p i).val.1)
  rw [Equiv.Perm.inv_def,Equiv.apply_symm_apply] at e
  exact e

abbrev suffix (x : Cell) := EqualizerRAM.back x.R.domain x.v

theorem inverse (x : Cell) (g : x.Y.ambient) (j : Fin x.points) :
    (suffix x g)⁻¹ j = x.v (x.Y.mixedAction.act (x.v.symm j) g) := by
  rw [← map_inv]
  change x.v (x.Y.mixedAction.toPerm g⁻¹ (x.v.symm j)) = _
  rw [map_inv,RightAction.inv_toPerm_apply]

theorem Access.suffixTable (w : Access Γ x) (m : Motion Γ x g) :
    Scan.Table Γ (fun i => suffix (x i) (g i)) := by
  have wi := w.weaken (under Γ fun i => (x i).points)
  have mi := m.weaken (under Γ fun i => (x i).points)
  have moved := wi.shift mi (fun z => (x z.1).v.symm z.2) w.allPoints
  have back : Scan.Table Γ (fun i => (suffix (x i) (g i))⁻¹) := by
    apply Scan.table w.points
    apply (wi.address _ moved).congr
    intro z
    rw [inverse]
    rfl
  exact Word.congr (back.inv w.points) fun _ => congrArg (Codec.permutation _).put (inv_inv _)

theorem Access.table (w : Access Γ x) (m : Motion Γ x g) :
    Scan.Table Γ (fun i => (x i).amb (g i)) :=
  ShortRead.block_table w.size w.points (m.frontTable w) (w.suffixTable m)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
