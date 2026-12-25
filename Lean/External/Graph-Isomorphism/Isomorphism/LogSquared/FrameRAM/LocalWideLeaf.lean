module

public import Isomorphism.LogSquared.FrameRAM.LocalLeaf

@[expose] public section

/-! # Pay for the active image from the width allowance and retain the passive inventory -/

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
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
open DualAxis GI.Service

def wideResidual {v : Node} {r W u n : ℕ} (t : Inventory v.profile r W u) (hr : 0 < r)
    (d : CoverLists v v.residual n) (x : v.H) : Panel (d.child x) r W u :=
  ⟨t.thin (passiveIn (d.coset x)),hr,d.inj x⟩

variable {r W u : α → ℕ} {v : α → Node} {l : ∀ i, List (v i).v.P.I}
  {m : ∀ i, (v i).Model} {t : ∀ i, Inventory (v i).profile (r i) (W i) (u i)}

namespace Loaded

theorem wideCodes (z : Loaded Γ (v := v) l m t) (hr : ∀ i, 0 < r i)
    {n : α → ℕ} (d : ∀ i, CoverLists (v i) (v i).residual (n i)) (x : ∀ i, (v i).H) :
    Panel.Codes Γ (v := fun i => (d i).child (x i)) (r := r) (W := W) (u := u)
      (fun i => wideResidual (t i) (hr i) (d i) (x i)) := by
  intro β Δ e inc y hy
  exact z.value inc (fun i => (y i).val) hy

theorem wideLeaf (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    (z : Loaded Γ (v := v) l m t) (fund : Allowance Γ r W) (h : Equipped Γ v)
    (small : ∀ i, (v i).v.active ≤ 130 * W i) : Solved Γ v := by
  obtain ⟨n,hn,fit⟩ := fund.space
  have order : ∀ i, (v i).residual.index ≤ n i ^ 130 := by
    intro i
    apply (residual_index (v i)).trans
    refine (Nat.pow_le_pow_right (by decide) (small i)).trans ?_
    rw [Nat.mul_comm 130, pow_mul]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide)
      (Nat.le_add_right (W i) ((r i)^2))).trans (fit i)) _
  have all := h
  obtain ⟨_,_,_,_,_,entry,_⟩ := h
  obtain ⟨d,hs,hr⟩ := entry.toData.lists (fun i => (v i).residual)
    entry.toSites.test (Cap.fixed_power hn 130) order
  apply CoverLists.solve d all entry.toData hs hr
  intro β Δ e inc x w
  let a := fun i => (d (e i)).child (x i)
  let p := fun i => wideResidual (t (e i)) (fund.positive (e i)) (d (e i)) (x i)
  exact Panel.solve main cv pol (v := a) (r := r ∘ e) (W := W ∘ e) (u := u ∘ e) p
    (fund.pull inc) (z.pool.pull inc)
    ((z.pull inc).wideCodes (fun i => fund.positive (e i)) (fun i => d (e i)) x) w

end Loaded
end Local

end Node

end GI.LogSquared.FrameRAM
end
