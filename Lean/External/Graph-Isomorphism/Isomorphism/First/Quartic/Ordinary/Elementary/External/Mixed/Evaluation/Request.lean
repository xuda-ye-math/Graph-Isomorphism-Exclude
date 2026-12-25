module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Faithful

@[expose] public section

/-!
# Feeding the displayed evaluator to the recursive transporter
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer
open GI.Vector.Affine.Frame.Coordinate


open GI.Primitive GI.RAM.ShortRead
variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Cell}

structure Prices (Γ : Formula.Context α) (x : α → Cell) : Prop where
  rates : Local.Prices Γ (fun i => (x i).size) (fun i => (x i).ℓ)
  gamma : ∀ i, Gamma (x i).d ((x i).Y.outer (x i).D.map.range.subtype).range
  bound : ∀ i, (x i).d.factorial ≤ 2^(x i).ℓ

theorem Prices.good (p : Prices Γ x) (i : α) : (x i).job.a.Good :=
  (x i).good (p.gamma i) (p.bound i)

theorem Prices.counters (p : Prices Γ x) : Prime.Rates Γ (fun i => (x i).job) :=
  Prime.Rates.ofLocal p.rates (fun _ => rfl)

theorem Prices.power (p : Prices Γ x) : Num Γ (fun i => 2^(x i).size) :=
  Principal.Grade.power (Num.const _ 2) p.rates.slots (p.rates.power 1)
    (fun _ => by decide) (fun i => Nat.pow_le_pow_right (by decide)
      (by rw [one_mul]; exact Nat.le_add_right _ _))

namespace Roster

variable (d : Roster Γ x)
include d

theorem flags : Mixed.Cover.Colors Γ (fun i => (x i).job.a) := by
  apply Mixed.Cover.colors d.positions d.letters
  apply Mixed.Cover.Shown.make (d.positions.liftFin _)
  apply d.colors.congr
  intro z
  exact congrArg bit (propext (Iff.trans eq_comm ((x z.1.1).Y.mem_fiber _ _).symm))

theorem visible (p : Prices Γ x) (g : Mail.Generators Γ (fun i => (x i).job)) :
    Prime.Visible Γ (fun i => (x i).job) := by
  have w := Mail.packet_of_generators g
    ⟨d.positions,d.positions.add d.points,p.power,p.rates.parameter,d.actual,p.good⟩
    ⟨d.positions,d.points,⟨_,p.power,fun _ => le_rfl⟩,d.anchors⟩ d.ambient d.flags
  exact Mail.visible w (fun i => (x i).ordered) p.good p.counters (fun i => (x i).genuine)

set_option maxHeartbeats 650000 in
theorem answer (p : Prices Γ x) (g : Mail.Generators Γ (fun i => (x i).job)) :
    Word Γ (fun i => Pullback.reply (x i).act
      ((x i).job.N.localSolve (x i).job.B.e (x i).positive
        (p.good i).1 (p.good i).2).answer) :=
  Cut.answer (x := fun i => (x i).job) (d.visible p g) p.counters (fun i => (x i).faithful) (fun i => (x i).genuine)

end Roster

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

