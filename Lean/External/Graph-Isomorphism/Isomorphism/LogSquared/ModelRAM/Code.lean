module

public import Isomorphism.LogSquared.ModelRAM.Enumeration

@[expose] public section

/-! # Reading and writing triples of model parameters -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

def code (b : Parameter) : Bits :=
  Codec.nat.put b.m ++ (Codec.nat.put b.p ++ (Codec.nat.put b.a ++ []))

variable {b : α → Parameter}

theorem encode (h : Given Γ b) : Word Γ (fun i => code (b i)) :=
  h.dim.put.append (h.prime.put.append (h.exponent.put.append (Word.const Γ [])))

theorem parse (h : Word Γ (fun i => code (b i))) : Given Γ b := by
  have p := (h.afterFields (Num.const _ 1)).congr (fun _ => First.Restrict.after_one _ _)
  have a := (p.afterFields (Num.const _ 1)).congr (fun _ => First.Restrict.after_one _ _)
  exact ⟨h.headField.congr (fun _ => field_zero _ _),
    p.headField.congr (fun _ => field_zero _ _),
    a.headField.congr (fun _ => field_zero _ _)⟩

end GI.LogSquared.Wide.Wire.ModelPlay
end
