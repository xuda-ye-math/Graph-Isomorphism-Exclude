module

public import Isomorphism.LogSquared.ModelRAM.Box
public import GITheory.LogSquared.Models.TryField
public import GIMachine.Quartic.Affine.Advance.Arithmetic

@[expose] public section

/-! # Reading attached trials and bounding both enumeration loops -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

variable {t : α → ℕ}

theorem trials (n : Num Γ t) :
    Archive.Visible Γ (fun _ j => code j.val) (fun i => (parameters (t i)).attach) := by
  apply Archive.Records.congr (parameters_visible n)
  intro i
  simp

theorem field_size (n : Num Γ t) (j : ∀ i, Trial (t i))
    (h : Given Γ (fun i => (j i).val)) :
    Num Γ (fun i => (j i).val.p ^ (j i).val.a) := by
  apply First.Quartic.Inflation.Affine.Principal.Grade.power h.prime h.exponent
    (Cap.fixed_power n 64) (fun i => (j i).fits.2.1.pos)
  intro i
  have w := (j i).fits
  have d := w.1
  exact (Nat.le_self_pow (by nlinarith) _).trans w.2.2.2

theorem matrix_count (n : Num Γ t) (j : ∀ i, Trial (t i))
    (h : Given Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((j i).val.p ^ (j i).val.a)^((j i).val.m * (j i).val.m)) :=
  First.Quartic.Inflation.Affine.Principal.Grade.power (field_size n j h) (h.dim.mul h.dim)
    (Cap.fixed_power n 64) (fun i => pow_pos (j i).fits.2.1.pos _) (fun i => (j i).fits.2.2.2)

end GI.LogSquared.Wide.Wire.ModelPlay
end
