module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Layers
public import GIMachine.Quartic.Affine.Labels.Radix
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.RowAction

@[expose] public section

/-!
# The actual number of labels and the line digit at every position

A fixed fourth power of the visible native rank bounds the number
of labels. The bound is taken after dropping the moving positions.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective
open scoped Classical

variable {α : Type} {Γ : Context α}

theorem fourth_num {k : α → ℕ} (hk : Num Γ k) : Num Γ (fun i => k i ^ 4) :=
  ((hk.mul hk).mul (hk.mul hk)).congr fun _ => by ring

variable {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief}

variable (h : Layers Γ u x C)

private theorem listLength {X : α → Type} {xs : ∀ i, List (X i)} {f : ∀ i, X i → ℕ}
    (hw : Word Γ (fun i => Codec.nat.list.put ((xs i).map (f i)))) :
    Num Γ (fun i => (xs i).length) :=
  (Restrict.count_num (xs := fun i => (xs i).map (f i)) hw).congr fun _ => List.length_map _

include h

theorem lineLength : Num Γ (fun i => (C i).lineSlots.length) :=
  listLength (xs := fun i => (C i).lineSlots) (f := fun _ j => j.val.val) h.others

theorem lineAt {j : ∀ i, Fin (C i).lineSlots.length} (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((C i).lineSlots.get (j i)).val.val) :=
  position (fun i => (C i).lineSlots) (fun _ a => a.val.val) h.others (k := j) hj

theorem widthAt {j : ∀ i, Fin (C i).lineSlots.length} (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (C i).lineCount ((C i).lineSlots.get (j i))) :=
  fourth_num (h.dimension (fun i => ((C i).lineSlots.get (j i)).val) (h.lineAt (j := j) hj))

theorem widths : Radix.Entries (Γ := Γ) (fun i => (C i).lineCount) (fun i => (C i).lineSlots) := by
  intro β Δ e inc j hj
  exact (h.weaken inc).widthAt (j := j) hj

theorem bound : Num Γ (fun i => Module.finrank (M i).powerBase.K (M i).V ^ 4) :=
  fourth_num (h.data.nativeRank C)

theorem count : Num Γ (fun i => (C i).lineRows.length) :=
  Radix.size (fun i => (C i).lineCount) (fun i => (C i).lineSlots)
    h.bound (fun i => (C i).lineRows_bound) h.lineLength
    ((h.liftFin (fun i => (C i).lineSlots.length)).widthAt (j := Sigma.snd) (Num.finIndex _ _))

theorem coordinate {r : ∀ i, Fin (C i).lineRows.length}
    {j : ∀ i, Fin (C i).lineSlots.length} (hr : Num Γ (fun i => (r i).val))
    (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((C i).lineRows.get (r i) ((C i).lineSlots.get (j i))).val) :=
  Radix.digit (fun i => (C i).lineCount) (fun i => (C i).lineSlots)
    h.bound (fun i => (C i).lineRows_bound) h.widths h.lineLength
    (fun i => (C i).lineSlots_spec.nodup) (k := r) hr (j := j) hj

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers
