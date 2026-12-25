module

public import Isomorphism.SingleExponential.Chief.Render.Parsed

@[expose] public section

/-!
# Charging every reached mixed root to the source and dimension
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
attribute [local irreducible] Frame.Chief.letterCount

open Mixed.EvaluationRAM.Header Mixed LabelScheme

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row) (g : (z.atom r).group)

theorem rowWeight :
    2 ^ (z.evalCell r g).Y.omegaWeight ≤ z.M.dimension ^ 128 * z.C.sourceWeight := by
  let D := (z.atom r).shortDisplay
  let : Group D.G := D.group
  let : Fintype D.X := D.points
  let : DecidableEq D.colors := D.decColors
  have h := (z.evalCell r g).node.omega_le D.charge.assign
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
  rw [pow_add]
  exact Nat.mul_le_mul D.letters D.charge.weight

theorem rowReserve {n : ℕ} (hn : z.C.sourceWeight ≤ n ^ wideSlotExponent) :
    Mixed.SingleExponential.cost (z.evalCell r g) z.rate ≤
      ((z.M.dimension ^ 128 * n ^ wideSlotExponent) *
        2 ^ (GI.Position.Batches.Mixed.Vector.Enumeration.raised z.rate).d) ^
        GI.Position.Batches.Mixed.Vector.State.totalFactor := by
  unfold Mixed.SingleExponential.cost Mixed.SingleExponential.price
  rw [Nat.mul_comm GI.Position.Batches.Mixed.Vector.State.totalFactor,Nat.pow_mul,Nat.pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    ((z.rowWeight r g).trans (Nat.mul_le_mul_left _ hn))) _

end Point

theorem Parsed.prices (h : Parsed Γ z r) (g : ∀ i, ((z i).atom (r i)).group)
    (width : Num (Γ.bindFin fun i => ((z i).evalCell (r i) (g i)).size)
      (fun a => (((z a.1).evalCell (r a.1) (g a.1)).D.localList
        (((z a.1).evalCell (r a.1) (g a.1)).slot a.2)).length)) :
    Mixed.SingleExponential.Prices Γ (fun i => (z i).evalCell (r i) (g i)) (fun i => (z i).rate) := by
  have hm := h.shown.data.dimension
  have scale := ChiefScan.Layers.adaptive_num h.shown.degree hm
  have depth := (Num.const Γ 100000).mul
    (Cap.fixed_power (Cap.log_num (scale.add (Num.const _ 2))) 2)
  refine ⟨fun i => (z i).admissible (r i) (g i),scale,depth,width,?_⟩
  obtain ⟨n,hn,hw⟩ := h.shown.weight
  have a := (Cap.fixed_power hm 128).mul (Cap.fixed_power hn wideSlotExponent)
  have b := adaptive_raised h.shown.degree h.shown.scale hm
    (fun i => (z i).M.dimension_pos_iff.mpr inferInstance)
  exact ⟨_,Cap.fixed_power (a.mul b) GI.Position.Batches.Mixed.Vector.State.totalFactor,
    fun i => (z i).rowReserve (r i) (g i) (hw i)⟩

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
