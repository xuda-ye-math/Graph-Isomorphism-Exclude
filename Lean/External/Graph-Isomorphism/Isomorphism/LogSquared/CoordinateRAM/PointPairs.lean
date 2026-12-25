module

public import Isomorphism.LogSquared.CoordinateRAM.PointKeys

@[expose] public section

/-! # Recover raw indices from the ordered quotient rows -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointTape

variable {X : α → Type} [∀ i, DecidableEq (X i)] {l : ∀ i, List (X i)}

def addr {Y : Type} [DecidableEq Y] (s : List Y) (j : Fin s.dedup.length) : Fin s.length :=
  ⟨_,List.idxOf_lt_length_of_mem (List.mem_dedup.mp (s.dedup.get_mem j))⟩

theorem addr_get {Y : Type} [DecidableEq Y] (s : List Y) (j : Fin s.dedup.length) :
    s.get (addr s j) = s.dedup.get j :=
  List.idxOf_get (addr s j).isLt

abbrev sheet (Γ : Formula.Context α) (l : ∀ i, List (X i)) :=
  Archive.Visible Γ (fun i => key (l i)) (fun i => (l i).dedup)

theorem indices (a : sheet Γ l) :
    Num (Γ.bindFin fun i => (l i).dedup.length)
      (fun z => (addr (l z.1) z.2).val) :=
  a.entries.headField.congr fun _ => field_zero _ _

def links (Γ : Formula.Context α) (l : ∀ i, List (X i)) (g : ∀ i, X i → X i) :=
  ∀ (j k : ∀ i, Fin (l i).length), Num Γ (fun i => (j i).val) →
    Num Γ (fun i => (k i).val) →
    Num Γ (fun i => bit (g i ((l i).get (j i)) = (l i).get (k i)))

theorem pairs (a : sheet Γ l) {g : ∀ i, X i → X i}
    (m : links ((Γ.bindFin fun i => (l i).dedup.length).bindFin fun z => (l z.1).dedup.length)
      (fun z => l z.1.1) (fun z => g z.1.1)) :
    Num ((Γ.bindFin fun i => (l i).dedup.length).bindFin fun z => (l z.1).dedup.length)
      (fun z => bit (g z.1.1 ((l z.1.1).dedup.get z.1.2) = (l z.1.1).dedup.get z.2)) := by
  let n := fun i => (l i).dedup.length
  have b : sheet (Γ.bindFin n) (fun z => l z.1) :=
    Archive.Visible.liftFin (l := fun i => (l i).dedup) (f := fun i => key (l i)) a n
  have h := m (fun z => addr (l z.1.1) z.1.2) (fun z => addr (l z.1.1) z.2)
    ((indices (l := l) a).liftFin (fun z => n z.1)) (indices (Γ := Γ.bindFin n) (l := fun z => l z.1) b)
  exact h.congr fun _ => by simp only [addr_get]

end PointTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
