module

public import GIReduce.LogSquared.Positions.TreeDualImageValid
public import GIReduce.LogSquared.Positions.TreeDualImageReady

@[expose] public section

/-!
# A full level from the original label maps
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Function GI.LogSquared.Models
variable {I H P : Type} [Group H] [Group P] {r p t : ℕ}
    {X : I → Type} [∀ i, Group (X i)] {F V : I → Type}
    [∀ i, Field (F i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (F i) (V i)]
    (l : ∀ i, H →* X i) (ψ : ∀ i, X i →* (V i ≃ₗ[F i] V i))
    (q : H →* P) (A : Named H I)

variable [∀ i, Finite (X i)] [∀ i, Finite (V i)] [∀ i, Finite (F i)]
    [Fact p.Prime] [∀ i, CharP (F i) p]
    (main : CFSG) (c : CoverFacts) (hr : highThreshold ≤ r)
    (hw : ∀ i, inheritedWidth (F i) (V i) ≤ r) (hz : ∀ i, (ψ i).ker ≤ center (X i))

variable [Fintype I] [Finite H] [∀ i, Finite (A.E i)]


open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service GI.LogSquared.Coordinates Module
variable {K U C : Type} [Field K] [AddCommGroup U] [Module K U]
    [Ring C] [Algebra K C] [Module Cᵐᵒᵖ U] [IsScalarTower K Cᵐᵒᵖ U]
    (ctx : Context K H U C) (v v₁ : U)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq H] (domain : Domain H Ω)
    [FiniteDimensional K U] [Finite K] [Module.Finite K C] [Algebra (ZMod p) K]
    {Z O : Type} {B : O → PassiveFactor p r} (data : PassiveData P Z B)
    [Fintype Z] [Fintype O] {W : ℕ}
    (hall : (∑ i, passiveWidth (B i)) + (∑ i, inheritedWidth (F i) (V i)) ≤ W)
    (hcost : r.sqrt * (∑ i, Nat.clog 2 (Nat.card (ψ i).ker)) ≤ 1024 * W)
    (ht : 64 * Named.orderRate ≤ t)
    (hj : ∀ x, q x = 1 → (∀ i, l i x = 1) → x = 1) (h : Gap A q.ker t)

include main c hr hw hz l ψ q domain data hall hcost ht hj h in
theorem actual_level :
    Nonempty (Level p r W (A.squareCost / 2) Z (Corrected ctx v v₁)
      (levelLimit r W * (finrank (ZMod p) K * finrank K U))) := by
  classical
  let R := fun i => (ready_slot (l i) (ψ i) main c hr (hw i) (hz i) (p := p)).some
  let _ : ∀ i, Finite (R i).G := fun i => Finite.of_surjective _ (R i).onto
  let s := fun i => (R i).site
  let f := fun i => (R i).projection.comp (l i).rangeRestrict
  let _ : Fintype ↥(leaders (axisAt s f)) := Fintype.ofFinite _
  have hactual : ∀ x, q x = 1 → (∀ i, actual l i x = 1) → x = 1 :=
    fun x hx he => hj x hx fun i => congrArg Subtype.val (he i)
  have o := applied s q (fun i => (R i).account) (actual l) (fun i => (R i).stripped)
    A main (data_small data) hactual (fun i => (l i).rangeRestrict_surjective)
    (fun i => (R i).onto) h
  have hp := (three_rates (a := normalCost) (b := lettersCost) (c := scanCost) hr).1
  have hpos : 0 < r.sqrt := Nat.sqrt_pos.mpr hp
  exact ⟨certifiedLevel (fun i => (R i).fixed) s f q (fun i => (R i).account) (actual l)
    (fun i => (R i).stripped) A o hcost hpos ctx v v₁ domain data hactual
    (fun i => (R i).price) hall ht⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

