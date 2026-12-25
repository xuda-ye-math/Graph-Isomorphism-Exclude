module

public import Isomorphism.LogSquared.FrameRAM.LocalFlatMotion
public import Isomorphism.LogSquared.FrameRAM.LocalAllowance
public import Isomorphism.LogSquared.ModelRAM.Tuple

@[expose] public section

/-! # The space of candidate submodules fits in the square-log reserve -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
variable {t : ∀ i, Flag.Index (a i).F (a i).V} {f : ∀ i, (a i).DualList}
open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)
open GI.LogSquared.Wide.Wire

structure Indexed (Γ : Formula.Context α) {a : α → Space}
    (t : ∀ i, Flag.Index (a i).F (a i).V) : Prop where
  count : Num Γ (fun i => (t i).n)
  row : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (t (e i)).n, Num Δ (fun i => (j i).val) →
      Known Δ (a := a ∘ e) (fun i => (t (e i)).row (j i))

theorem Indexed.pull (d : Indexed Γ (a := a) t) {β : Type} {Δ : Formula.Context β}
    {e : β → α} (inc : Inclusion Γ Δ e) :
    Indexed Δ (a := a ∘ e) (fun i => t (e i)) := by
  refine ⟨d.count.weaken inc,?_⟩
  intro γ Ξ k w
  exact d.row (Loaded.extend inc w)

abbrev Space.dim (b : Space) := finrank b.F b.V

theorem Space.volume (b : Space) (l : b.DualList) {r : ℕ} (h : b.width ≤ r) :
    l.rows.length ^ b.dim ≤ 2^(r^2) := by
  let _ : Finite b.Forms := Finite.of_injective _ (RegularOrder.number l).injective
  have d : b.dim ≤ r := (Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide : 1 < 2)
    (Finite.one_lt_card (α := b.F)))).trans h
  have f := GI.Abelian.Heavy.Normalizer.card_dimension b.F (Dual b.F b.V)
  rw [Subspace.dual_finrank_eq] at f
  rw [l.length]
  refine (Nat.pow_le_pow_left f b.dim).trans ?_
  rw [← pow_mul,pow_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul h d)

theorem Paired.volume (d : Paired Γ f) {r W : α → ℕ} (b : Allowance Γ r W)
    (h : ∀ i, (a i).width ≤ r i) :
    Num Γ (fun i => (f i).rows.length ^ (a i).dim) := by
  obtain ⟨_,n,he⟩ := b.space
  apply (clipped n d.length d.toRead.dim (fun i => List.length_pos_of_mem ((f i).all 0))).congr
  intro i
  exact min_eq_right (((a i).volume (f i) (h i)).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ _)).trans (he i)))
end Local

end Node

end GI.LogSquared.FrameRAM
end
