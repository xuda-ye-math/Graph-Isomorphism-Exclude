module

public import Isomorphism.LogSquared.FactorRAM.Criterion

@[expose] public section

/-! # Visible action of an automorphism on any three-cycle -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.FactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.Cascade (allowance capacity)

open GI.Tables.Label.Decode GI.Alternating
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall)
namespace Turning

structure Visible (Γ : Formula.Context α) {m : α → ℕ} (u : ∀ i, MulAut (Alt (m i))) : Prop where
  size : Num Γ m
  large : ∀ i, 7 ≤ m i
  apply : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, Alt (m (e i)), Scan.Table Δ (fun i => (a i).val) →
    Scan.Table Δ (fun i => (u (e i) (a i)).val)

variable {m : α → ℕ} {u : ∀ i, MulAut (Alt (m i))}

namespace Visible
variable (h : Visible Γ u)
include h

theorem liftFin (n : α → ℕ) : Visible (Γ.bindFin n) (fun z => u z.1) := by
  refine ⟨h.size.liftFin n,fun z => h.large z.1,?_⟩
  intro β Δ e inc
  exact h.apply (e := fun i => (e i).1)
    ⟨fun j => inc.port (some j),fun j i => inc.value (some j) i⟩

theorem fixed (x y a b d : ∀ i, Fin (m i))
    (hx : Num Γ (fun i => (x i).val)) (hy : Num Γ (fun i => (y i).val))
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))
    (hd : Num Γ (fun i => (d i).val)) :
    Num Γ (fun i => bit ((cycle (a i) (b i) (d i)).val (x i) = x i ↔
      (u i (cycle (a i) (b i) (d i))).val (y i) = y i)) := by
  let t := fun i => cycle (a i) (b i) (d i)
  have before : Scan.Table Γ (fun i => (t i).val) := cycle_table a b d h.size ha hb hd
  have after := h.apply (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ t before
  exact iff_bit
    (Direct.Mask.equal (x := fun i => (t i).val (x i)) (y := x) (before.apply (j := x) hx) hx)
    (Direct.Mask.equal (x := fun i => (u i (t i)).val (y i)) (y := y)
      (after.apply (j := y) hy) hy)

end Visible

end Turning

end GI.LogSquared.Wide.Wire.FactorPlay
end
