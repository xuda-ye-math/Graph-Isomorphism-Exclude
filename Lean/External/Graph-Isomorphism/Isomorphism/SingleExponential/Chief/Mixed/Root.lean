module

public import Isomorphism.SingleExponential.Chief.Mixed.Frame
public import Isomorphism.First.Enumeration.Mixed.Evaluation.Query

@[expose] public section

/-!
# The marked root and the observable scale of a complete mixed test
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

open Formula Image GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.Auxiliary.SingleExponential EvaluationRAM GI.Position.Equalizer
open GI.Position.Batches.Mixed.Vector.Enumeration

theorem same_root {r x : Job} (v : (machine Job.packet).Visit r x) :
    ∃ z, x = { r with z := z } := by
  induction v with
  | root => exact ⟨_,rfl⟩
  | @child a b _ h ih =>
    obtain ⟨z,rfl⟩ := ih
    simp only [machine] at h
    obtain ⟨i,q,t,c,rfl,_⟩ := Job.edge _ (k := b) h
    exact ⟨_,rfl⟩

variable {x : EvaluationRAM.Cell} {s : Scales}

def root (aux : Solver) (h : Admissible x s) : Job where
  B := h.base
  A := h.guide
  policy := rfl
  aux := @aux x.p x.prime
  z := ⟨x.node,x.node.start,le_rfl,x.node.localWidths_valid h.guide.W.positive⟩

theorem root_valid (aux : Solver) (h : Admissible x s) : Valid aux (root aux h) :=
  ⟨rfl,⟨fun _ => rfl,fun _ => rfl⟩,rfl,
    Anchored.regular x.Y x.D.positions x.D.localList x.D.complete x.D.full,
    x.faithful,x.genuine,x.ordered⟩

def cost (x : EvaluationRAM.Cell) (s : Scales) := price x.Y.omegaWeight (raised s).d

theorem root_cost (aux : Solver) (h : Admissible x s) :
    (root aux h).reserve = cost x s := rfl

structure Prices {α : Type} (Γ : Context α) (x : α → EvaluationRAM.Cell) (s : α → Scales) :
    Prop where
  valid : ∀ i, Admissible (x i) (s i)
  scale : Num Γ (fun i => (s i).d)
  depth : Num Γ (fun i => (x i).ℓ)
  width : Num (Γ.bindFin fun i => (x i).size)
    (fun z => ((x z.1).D.localList ((x z.1).slot z.2)).length)
  reserve : ∃ c, Num Γ c ∧ ∀ i, cost (x i) (s i) ≤ c i

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {x : α → EvaluationRAM.Cell} {s : α → Scales}

theorem values {B : α → Cover.Board} {f : ∀ i, (B i).X → ℕ}
    (h : Word Γ (fun i => Codec.nat.list.put ((B i).d.points.map (f i)))) :
    Selector.Values Γ B f := by
  apply h.congr
  intro i
  change _ = Codec.nat.list.put (List.ofFn (f i ∘ (B i).slot))
  rw [List.ofFn_eq_map,← Ordered.listing (B i).d,List.map_map]

namespace Prices

variable (p : Prices Γ x s) (r : Roster Γ x) (aux : Solver)

abbrev start (i : α) := root aux (p.valid i)

include p r

theorem widths : Selector.Values Γ (fun i => (x i).board)
    (fun i => (p.valid i).guide.width) := by
  apply Selector.Values.make r.positions
  apply (Selector.maximum (Num.const _ 1) (Cap.log_num p.width)).congr
  intro z
  rw [(x z.1).localOrder]
  rfl

theorem parameter : Num Γ (fun i => (x i).base.t) :=
  p.depth.add ((GI.RAM.Quartic.Binary.log (GI.RAM.Quartic.Binary.ofNum r.positions)).add
    (Num.const _ 1))

include aux

theorem masks : Num Γ (fun i => 2^(x i).size) := by
  obtain ⟨_,h,le⟩ := p.reserve
  exact (Cap.capped h r.positions).congr fun i =>
    min_eq_right ((root aux (p.valid i)).masks.trans (le i))

theorem threshold : Num Γ (fun i => 2^(x i).base.t) := by
  obtain ⟨_,h,le⟩ := p.reserve
  exact (Cap.capped h (p.parameter r)).congr fun i =>
    min_eq_right ((root aux (p.valid i)).threshold.trans (le i))

end Prices

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential
