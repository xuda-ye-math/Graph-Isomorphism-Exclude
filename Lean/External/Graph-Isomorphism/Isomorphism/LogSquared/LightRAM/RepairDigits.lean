module

public import Isomorphism.LogSquared.LightRAM.Forward
public import Isomorphism.LogSquared.LightRAM.RepairLists

@[expose] public section

/-! # Access the cyclic rows and the transported right rows in any input context -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination
open GI.RAM.Auxiliary.SingleExponential

namespace Repair

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows MulOpposite

variable {α : Type} {Γ : Formula.Context α} {t : α → Patch} {aux : Solver}

def Values (Γ : Formula.Context α) (t : α → Patch)
    (v : ∀ i, Fin (t i).x.N.m → (t i).x.N.V) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (j : ∀ i, Fin (t (e i)).x.N.m) (k : ∀ i, Fin (t (e i)).x.N.n),
      Num Δ (fun i => (j i).val) → Num Δ (fun i => (k i).val) →
      Word Δ (fun i => Elimination.row (Coordinates.fromBasis (t (e i)).x.B.e).tests
        ((t (e i)).b.repr (v (e i) (j i)) (k i)))

namespace Data

variable (h : Data aux Γ t)
include h

theorem left : Values Γ t (fun i => (t i).left) := by
  intro β Δ e inc j k hj hk
  have z := h.visible.pull (Δ := Δ) e inc.port inc.value
  exact z.digit (fun i => (t (e i)).left (j i))
    (z.multiply j hj (fun i => (t (e i)).x.N.x) z.data.source) k hk

theorem right (r : ∀ i, (t i).S) (hr : Scan.Table Γ (fun i => (t i).u (r i))) :
    Values Γ t (fun i => (t i).right (r i)) := by
  have inv : Scan.Table Γ (fun i => (t i).x.amb ((t i).tail (r i))⁻¹) :=
    Word.congr ((h.tail r hr).inv h.degree) (fun _ => by simp only [map_inv])
  intro β Δ e inc j k hj hk
  have z := h.visible.pull (Δ := Δ) e inc.port inc.value
  have ys := z.multiply j hj (fun i => (t (e i)).x.N.y) z.data.target
  exact z.digit (fun i => (t (e i)).right (r (e i)) (j i))
    (z.move (fun i => ((t (e i)).tail (r (e i)))⁻¹) (Word.weaken inv inc) _ ys) k hk

end Data
end Repair

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
