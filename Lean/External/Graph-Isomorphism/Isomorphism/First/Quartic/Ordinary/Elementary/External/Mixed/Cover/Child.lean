module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Restrict

@[expose] public section

/-!
# The ordered color data of each recursive job
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open Formula Image GI.Position.Equalizer GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.Tables

open GI.Position.Batches Local
open GI.RAM.First.Affine.Chart

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

open EqualizerRAM

section

variable (A : Task) (i : A.Index) (q : A.N.Vector A.C.p i)
  (hq : A.N.Valid A.C.p i q) (e : A.N.Coefficients A.C.p i q)

theorem below_flags (j : Fin (board (A.below i q hq e)).n) :
    flagged (A.below i q hq e) j ↔ flagged A (Child.embed A.N.R A.C.p i j) := by
  unfold flagged
  rw [show (board A).slot (Child.embed A.N.R A.C.p i j) = _ from Child.slot_embed _ _ _ _]
  exact A.N.A.shrink_status _ _

theorem below_aligned (j k : Fin (board (A.below i q hq e)).n) :
    aligned (A.below i q hq e) j k ↔
      aligned A (Child.embed A.N.R A.C.p i j) (Child.embed A.N.R A.C.p i k) := by
  unfold aligned
  rw [show (board A).slot (Child.embed A.N.R A.C.p i j) = _ from Child.slot_embed _ _ _ _,
      show (board A).slot (Child.embed A.N.R A.C.p i k) = _ from Child.slot_embed _ _ _ _]
  rfl

end

theorem Colors.below (h : Colors Γ a) (i : ∀ z, (a z).Index)
    (q : ∀ z, (a z).N.Vector (a z).C.p (i z))
    (hq : ∀ z, (a z).N.Valid (a z).C.p (i z) (q z))
    (e : ∀ z, (a z).N.Coefficients (a z).C.p (i z) (q z))
    (u : Shown Γ (board ∘ a) (fun z => (a z).C.p.atRow (i z))) :
    Colors Γ (fun z => (a z).below (i z) (q z) (hq z) (e z)) := by
  let f := fun z => Child.embed (a z).N.R (a z).C.p (i z)
  have s := Slots.ofWord (Γ := Γ) (f := f) (Shown.size u)
    ((h.retained i u).congr fun _ => (Child.code ..).symm)
  exact h.select (b := fun z => (a z).below (i z) (q z) (hq z) (e z)) f s
    (fun z => below_flags (a z) (i z) (q z) (hq z) (e z))
    (fun z => below_aligned (a z) (i z) (q z) (hq z) (e z))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

