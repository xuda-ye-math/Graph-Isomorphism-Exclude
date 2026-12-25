module

public import Isomorphism.LogSquared.ModelRAM.Format

@[expose] public section

/-! # Pointwise operations and equality on power coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)
open GI.RAM.Quartic.Affine.Radical (vector_word vector_at)

variable {u : α → Format} {x y c : ∀ i, (u i).V}

theorem Supply.zero (s : Supply Γ u) : Value Γ u (fun _ => 0) := by
  apply vector_word s.degree
  exact Coeff.zero _ _

theorem Supply.one (s : Supply Γ u) : Value Γ u (fun _ => PowerCode.unitVector 0) :=
  unit s.prime s.degree (fun _ => 0) (Num.const Γ 0)

theorem Value.entries (hx : Value Γ u x) :
    Coeff (Γ.bindFin fun i => (u i).a) (fun z => x z.1 z.2) :=
  vector_at (Γ := Γ.bindFin fun i => (u i).a) (v := fun z => x z.1) (hx.lift _) Sigma.snd
    (Num.finIndex Γ (fun i => (u i).a))

theorem Value.add (hx : Value Γ u x) (hy : Value Γ u y) (s : Supply Γ u) :
    Value Γ u (fun i => x i + y i) := by
  apply vector_word s.degree
  exact hx.entries.add hy.entries (s.prime.liftFin _)

theorem Value.neg (hx : Value Γ u x) (s : Supply Γ u) :
    Value Γ u (fun i => - x i) := by
  apply vector_word s.degree
  exact hx.entries.neg (s.prime.liftFin _)

theorem Value.eq (hx : Value Γ u x) (hy : Value Γ u y) (s : Supply Γ u) :
    Num Γ (fun i => bit (x i = y i)) := by
  apply (bit_forall s.degree (q := fun i j => (x i j).val = (y i j).val)
    (bit_eq_num hx.entries.num hy.entries.num)).congr
  intro i
  apply congrArg bit
  apply propext
  exact ⟨fun h => funext fun j => ZMod.val_injective _ (h j),fun e j => by rw [e]⟩

end GI.LogSquared.Wide.Wire.ModelPlay
end
