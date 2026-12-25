module

public import Isomorphism.LogSquared.ModelRAM.Matrices

@[expose] public section

/-! # Preparing every candidate from the length of the local table alone -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

def attempts (t : α → ℕ) := fun i => (parameters (t i)).attach.length

abbrev Position (t : α → ℕ) := Σ i, Fin (attempts t i)

def current (t : α → ℕ) (z : Position t) : Trial (t z.1) :=
  (parameters (t z.1)).attach.get z.2

variable {t : α → ℕ}

theorem prepared (h : Num Γ t) :
    Space (Γ.bindFin (attempts t)) (fun z => Format.ofTrial (current t z))
      (fun z => (current t z).val.m) :=
  space (h.liftFin (attempts t)) (current t)
    (parse (Γ := Γ.bindFin (attempts t)) (b := fun z => (current t z).val) (trials h).entries)

theorem table_arrays (h : Num Γ t) :
    Archive.Visible (Γ.bindFin (attempts t)) (fun z => (Format.ofTrial (current t z)).matrix)
      (fun z => arrays (Format.ofTrial (current t z)).table.rows (current t z).val.m) :=
  (prepared h).matrices

end GI.LogSquared.Wide.Wire.ModelPlay
end
