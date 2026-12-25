module

public import Isomorphism.First.Enumeration.Mixed.Selection.Seed
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Solve
public import GIReduce.Bound.Ordinary.TopPrincipal.Enumeration.Mixed.Evaluation

@[expose] public section

/-!
# The weighted evaluation job and its leaf presentation
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer GI.Primitive
open GI.Position.Batches.Mixed.Vector.Enumeration

structure Admissible (x : Cell) (s : Scales) : Prop where
  degree : 5 ≤ s.d
  count : x.size ≤ s.d^10
  depth : x.ℓ ≤ 100000*s.r^2
  gamma : Gamma s.d (x.Y.outer x.D.map.range.subtype).range

structure EnumerationPrices {α : Type} (Γ : Context α) (x : α → Cell) (s : α → Scales) : Prop where
  valid : ∀ i, Admissible (x i) (s i)
  scale : Num Γ (fun i => (s i).d)
  depth : Num Γ (fun i => (x i).ℓ)
  width : Num (Γ.bindFin fun i => (x i).size)
    (fun z => ((x z.1).D.localList ((x z.1).slot z.2)).length)
  reserve : ∃ c, Num Γ c ∧ ∀ i, (x i).Y.enumerationPrice (s i) ≤ c i

namespace Admissible

variable {x : Cell} {s : Scales} (h : Admissible x s)

abbrev guide := rootGuide x.node s x.widened.anchor_injective x.positive h.degree
  rfl h.count h.depth h.gamma

abbrev base : Prime.Base := { x.base with policy := some h.guide }

abbrev task (z : x.base.setup.Job) : Local.Task := ⟨h.base.setup,z⟩

abbrev job : Prime.Job := ⟨h.base,x.job.z⟩

theorem good : h.job.a.Good :=
  ⟨le_rfl,root_good x.node s x.widened.anchor_injective x.positive h.degree
    rfl h.count h.depth h.gamma⟩

theorem clock : h.base.setup.reserve ≤ x.Y.enumerationPrice s := h.guide.clock_le

include h

theorem cutoff : 2^x.base.t ≤ x.Y.enumerationPrice s :=
  (h.guide.threshold.trans h.guide.room_le).trans h.guide.clock_le

theorem positions : 2^x.size ≤ x.Y.enumerationPrice s := by
  have a : x.size ≤ x.Y.omegaWeight := h.guide.degree_le
  unfold Layout.enumerationPrice price
  apply Nat.pow_le_pow_right (by decide)
  exact (a.trans (Nat.le_add_right _ _)).trans
    (Nat.le_mul_of_pos_left _ ((by decide : 0 < 24 * GI.Selection.letterFactor).trans_le (Nat.le_add_left _ _)))

end Admissible

namespace Cell

variable (x : Cell)

abbrev board : Cover.Board := Cover.board x.job.a

theorem localOrder (y : x.X) :
    (x.D.localList y).length = Nat.card (x.Y.locals (x.Y.color y)) := by
  let := Fintype.ofList (x.D.localList y) (x.D.full y)
  rw [Nat.card_eq_fintype_card,← List.toFinset_card_of_nodup (x.distinct y)]
  exact congrArg Finset.card (Finset.eq_univ_of_forall (fun a =>
    List.mem_toFinset.mpr (x.D.full y a)))

end Cell

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM
