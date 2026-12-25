module

public import Isomorphism.LogSquared.CoordinateRAM.MatrixAccess

@[expose] public section

/-! # Compute both finite sums of the rational projection -/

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

variable (s : Space Γ B (fun i => m i+2)) (w : MatrixAccess Γ c b B ρ)
    (hj : Num Γ j) (ht : Num Γ (fun i => t i+2)) (h : ∀ i, Carries (ρ i) (j i) (τ i))
include s w hj ht h

variable (hc : Nonunit.Visible Γ c) (hx : Entries Γ c b x)
include hc hx

theorem readDifferences :
    Entries Γ c b (fun i => differences (B i).p (τ i) (x i)) := by
  unfold differences
  intro δ Ξ l' f' j' hj'
  refine sumForms (b := b) hc s.field.prime
    (fun i r => x i - move (τ i) (constantTail (t i) (B i).K r.val) (x i)) ?_ l' f' j' hj'
  intro β Δ e u r hr
  have v := spacePull s u
  have d := constantLine (m := fun z => t (e z)) v.field (ht.weaken u) hr
  intro δ' Ξ' l'' f'' j'' hj''
  refine Entries.sub (Γ := Δ) (c := fun z => c (e z)) (b := fun z => b (e z)) (x := fun z => x (e z))
    (y := fun z => move (τ (e z)) (constantTail (t (e z)) (B (e z)).K (r z).val) (x (e z)))
    (fun {_ _} _ i' k hk => hx _ (chain u i') k hk) ?_ (hc.weaken u) l'' f'' j'' hj''
  intro γ Θ a o k hk
  exact translate (τ := fun z => τ (e z)) (ρ := fun z => ρ (e z)) (x := fun z => x (e z))
    (c := fun z => c (e z)) (b := fun z => b (e z)) v (w.pull u) (hj.weaken u) (ht.weaken u) (fun z => h (e z))
    (fun z => constantTail (t (e z)) (B (e z)).K (r z).val) d (hx.weaken u) a o k hk

variable [∀ i, Algebra (ZMod (B i).p) (B i).K]
    (l : ∀ i, Dual (ZMod (B i).p) (B i).K)
    (base : ∀ i (x : (B i).K), l i x = (show (B i).V from x) 0)

include base
theorem readCollection (le : ∀ i, t i+2 ≤ m i+2) :
    Entries Γ c b (fun i => collected (B i).table (l i) (τ i) (x i)) := by
  unfold collected
  have table := shortTable s ht le
  intro δ Ξ l' f' j' hj'
  refine sumForms (b := b) hc table.count
    (fun i r => move (τ i) (centered (l i) ((directions (B i).table (t i)).get r)) (x i)) ?_ l' f' j' hj'
  intro β Δ e u r hr
  have v := spacePull s u
  have d := centeredRow (fun z => l (e z)) (fun z => base (e z))
    v (ht.weaken u) (fun z => le (e z)) r hr
  intro γ Θ a o k hk
  exact translate (τ := fun z => τ (e z)) (ρ := fun z => ρ (e z)) (x := fun z => x (e z))
    (c := fun z => c (e z)) (b := fun z => b (e z)) v (w.pull u) (hj.weaken u) (ht.weaken u) (fun z => h (e z))
    (fun z => centered (l (e z)) ((directions (B (e z)).table (t (e z))).get (r z))) d
    (hx.weaken u) a o k hk

end ColumnPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
