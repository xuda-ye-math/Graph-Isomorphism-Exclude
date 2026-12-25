module

public import GITheory.LogSquared.Models.Parameters
public import Isomorphism.First.Quartic.Ordinary.RowWeight.Arithmetic
public import GIMachine.First.Cap.Log
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Filter

@[expose] public section

/-! # Filtering the rank and field parameters with binary comparisons -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

variable {t : α → ℕ} {b : α → Parameter}

structure Given (Γ : Formula.Context α) (b : α → Parameter) : Prop where
  dim : Num Γ (fun i => (b i).m)
  prime : Num Γ (fun i => (b i).p)
  exponent : Num Γ (fun i => (b i).a)

theorem width_num (n : Num Γ t) : Num Γ (fun i => Models.width (t i)) :=
  Binary.log (Binary.ofNum (Cap.fixed_power n 64))

theorem fits (n : Num Γ t) (u : Given Γ b) :
    Num Γ (fun i => bit (Models.Fits (t i) (b i))) := by
  have d := Binary.le (Binary.ofNum (Num.const Γ 20)) (Binary.ofNum u.dim)
  have p := GI.Quartic.OrdinaryRAM.Regular.Rows.Weight.prime u.prime
  have a := Binary.le (Binary.ofNum (Num.const Γ 1)) (Binary.ofNum u.exponent)
  have q := Binary.pow (Binary.ofNum u.prime) u.exponent
  have c := Binary.le (Binary.pow q (u.dim.mul u.dim)) (Binary.ofNum (Cap.fixed_power n 64))
  exact bit_and d (bit_and p (bit_and a c))

end GI.LogSquared.Wide.Wire.ModelPlay
end
