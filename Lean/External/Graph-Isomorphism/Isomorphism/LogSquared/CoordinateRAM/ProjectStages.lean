module

public import Isomorphism.LogSquared.CoordinateRAM.RationalPass

@[expose] public section

/-! # Pay for every reached projection from the original matrix space -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

namespace ColumnPlay

open GI.LogSquared.Coordinates.Native.Descent
open GI.LogSquared.Wide.Wire.ModelPlay
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Matrix Module
open scoped MatrixGroups

variable {B : α → Format} {m t j : α → ℕ}
    {v : ∀ i, Fin (t i) → (B i).K}
open GI.LogSquared.Coordinates.Native.TensorIndex
variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime] {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}


open TensorPlay
variable {ρ : ∀ i, SL(m i+2,(B i).K) →* (Dual (K i) (V i) ≃ₗ[K i] Dual (K i) (V i))}
    {τ : ∀ i, Full (t i+1) (B i).K (K i) (Dual (K i) (V i))}
    {x : ∀ i, Dual (K i) (V i)}

variable [∀ i, Algebra (ZMod (B i).p) (B i).K]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (x : (B i).K), l i x = (show (B i).V from x) 0)

variable [∀ i, Fintype (B i).K] (s : Space Γ B (fun i => m i+2)) (w : MatrixAccess Γ c b B ρ)
    (hc : Nonunit.Visible Γ c)
include s w hc base

theorem projectStages : Projects Γ c b l ρ := by
  intro β Δ e u r t hr sz τ h γ Θ a o y hy δ Ξ d z i hi
  have ht : Num Δ (fun i => t i+2) :=
    ((s.dim.weaken u).sub (hr.add (Num.const Δ 1))).congr fun i => by
      have := sz i
      omega
  let v := chain u o
  exact readProjection (x := y) (τ := fun z => τ (a z)) (ρ := fun z => ρ (e (a z)))
    (b := fun z => b (e (a z))) (c := fun z => c (e (a z)))
    (spacePull s v) (w.pull v) (hr.weaken o) (ht.weaken o) (fun z => h (a z))
    (hc.weaken v) (@hy) (fun z => l (e (a z))) (fun z => base (e (a z)))
    (fun z => by have := sz (a z); omega) d z i hi

variable [∀ i, DecidableEq (Dual (K i) (V i))]

theorem selectForm (hn : Num Γ n) {f : ∀ i, List (Dual (K i) (V i))}
    (a : FormList Γ c b f) :
    Entries Γ c b (fun i =>
      (GI.LogSquared.Classical.Natural.vector (l i)
        (GI.LogSquared.Coordinates.Native.Readout.labels (m i)) (ρ i) (f i)).getD 0) := by
  have hm : Num Γ m := (s.dim.sub (Num.const Γ 2)).congr fun _ => Nat.add_sub_cancel _ _
  have pr : Projects Γ c b l ρ := by
    intro β Δ e u r t hr sz τ h γ Θ d z y hy δ Ξ g inc j hj
    exact projectStages l base s (@w) hc e u r t hr sz τ h d z y (@hy) g inc j hj
  intro β Δ e u j hj
  exact scanValue l ρ hc hn hm a (@pr) e u j hj

end ColumnPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
