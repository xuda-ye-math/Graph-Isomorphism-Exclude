module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Kernel
public import GIMachine.First.Quartic.LabelScheme.Schreier

@[expose] public section

/-!
# Point orbits in the nonfaithful position action
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)
open GI.RAM.ShortRead GI.Position.Batches
open Mixed.Local (Task)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.LabelScheme GI.Position.Equalizer
open GI.RAM.First.Affine.Chart

abbrev VisiblePoint (Γ : Context α) (a : α → Task) (x : ∀ i, (a i).N.X) :=
  Num Γ (fun i => ((board (a i)).rank (x i)).val)

abbrev reps (x : Task) (i : x.N.X) := Sift.orbitReps (ρ x) i x.N.R.actual

theorem value (t : Task) (x : t.N.X) (g : t.N.L) :
    (t.act g⁻¹ (Fin.castAdd t.S.b ((board t).rank x))).val =
      ((board t).rank ((ρ t).act x g)).val := by
  rw [Mixed.Cover.first]
  apply congrArg Fin.val
  apply (board t).rank.symm.injective
  rw [Equiv.symm_apply_apply]
  change (board t).slot (Mixed.Cover.image t (t.N.η g⁻¹) ((board t).rank x)) = _
  rw [map_inv,map_inv,Ordered.inverse_apply]
  rw [show (board t).slot ((board t).rank x) = x from (board t).rank.symm_apply_apply _]
  rfl

namespace Input

variable {x y : ∀ i, (a i).N.X} (h : Input Γ a) (v : VisiblePoint Γ a x)

include h v

theorem move (g : ∀ i, (a i).N.L) (hg : Scan.Table Γ (fun i => (a i).act (g i))) :
    VisiblePoint Γ a (fun i => (ρ (a i)).act (x i) (g i)) := by
  have visible : Scan.Table Γ (fun i => (a i).act (g i)⁻¹) :=
    Word.congr (hg.inv h.masks.width) (fun i => congrArg (Codec.permutation _).put
      (map_inv (a i).act (g i)).symm)
  exact (visible.apply (j := fun i => Fin.castAdd (a i).S.b ((board (a i)).rank (x i))) v).congr
    fun _ => value _ _ _

theorem compareAll :
    Seed.Matches Γ (fun i => ρ (a i)) x (fun i => (a i).act) := by
  intro β Δ e r he g u hg hu
  have k := h.pull (Δ := Δ) e r he
  have z : VisiblePoint Δ (a ∘ e) (fun i => x (e i)) := Num.pull v e r he
  apply (bit_eq_num (k.move z g hg) (k.move z u hu)).congr
  intro i
  rw [Fin.val_inj,Equiv.apply_eq_iff_eq]
  rfl

theorem orbit :
    PermList Γ (fun i => (reps (a i) (x i)).map (a i).act) :=
  Seed.stages (fun i => ρ (a i)) x (fun i => (a i).act) (fun i => (a i).N.R.actual)
    h.masks.width h.masks.count h.masks.actual (fun _ => Sift.orbitReps_length _ _ _)
    (h.compareAll v)

theorem fixed :
    PermList Γ (fun i => (Sift.stabilizerList (ρ (a i)) (x i)
      (a i).N.R.actual).map (a i).act) :=
  Schreier.list (ρ := fun i => ρ (a i)) (x := x) (f := fun i => (a i).act)
    (h.compareAll v) h.masks.width (fun i => reps (a i) (x i)) (h.orbit v)
    (fun i => (a i).N.R.actual) h.masks.actual

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
