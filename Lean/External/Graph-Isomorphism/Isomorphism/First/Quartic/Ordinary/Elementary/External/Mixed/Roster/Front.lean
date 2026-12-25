module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Roster.Address
public import GIMachine.First.Restrict.Keep

@[expose] public section

/-!
# The position prefix and anchor columns

Anchors are ranks in the suffix domain. They do not include the
position prefix offset; that offset is only added for table lookup.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α} {x : α → Cell}

theorem Access.anchor (h : Access Γ x) (a : ∀ i, (x i).X) (ha : Site Γ x a) :
    Num Γ (fun i => ((x i).v ((x i).Y.identityPoint (a i))).val) :=
  h.address _ (pack (x := x) (p := fun i => (x i).Y.identityPoint (a i))
    ha (h.unit (here Γ) a ha))

theorem Access.anchors (h : Access Γ x) : Word Γ (fun i => (x i).anchors) := by
  have m := (h.weaken (under Γ fun i => (x i).D.positions.length)).anchor
    (fun z => (x z.1).D.positions.get z.2) (allSites (x := x))
  have body := Restrict.map_fields_word (l := fun i => (x i).D.positions)
    (f := fun i a => ((x i).v ((x i).Y.identityPoint a)).val) h.count m
  have head := h.count.congr (n := fun i =>
    (EqualizerRAM.ranks (x i).R.positionsDomain (x i).R.domain (x i).v).length)
    (fun _ => (List.length_map _).symm)
  exact head.put.append body

abbrev front (z : Cell) := Ordered.outer z.Y.action z.R.positionsDomain

variable {g : ∀ i, (x i).Y.ambient}

theorem front_apply (z : Cell) (v : z.Y.ambient) (a : z.X) :
    front z v (pos z a) = pos z (v.val.outer a) := by
  change pos z (v.val.outer ((pos z).symm (pos z a))) = _
  rw [Equiv.symm_apply_apply]

theorem front_inv (z : Cell) (v : z.Y.ambient) (a : z.X) :
    (front z v)⁻¹ (pos z a) = pos z (v.val.outer⁻¹ a) := by
  rw [←map_inv,front_apply]
  rfl

theorem Motion.frontTable (w : Access Γ x) (h : Motion Γ x g) :
    Scan.Table Γ (fun i => front (x i) (g i)) := by
  apply Scan.table w.size
  have t := h.outer (under Γ fun i => (x i).size)
    (fun z => (x z.1).slot z.2) (allSlots (x := x))
  exact site.mp t

theorem Access.previous (w : Access Γ x) (h : Motion Γ x g)
    (a : ∀ i, (x i).X) (ha : Site Γ x a) :
    Site Γ x (fun i => (g i).val.outer⁻¹ (a i)) := by
  apply site.mpr
  apply (((h.frontTable w).inv w.size).apply (j := fun i => pos (x i) (a i)) (site.mp ha)).congr
  intro i
  rw [front_inv]

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
