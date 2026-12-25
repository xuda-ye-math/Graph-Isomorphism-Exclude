module

public import Isomorphism.First.Enumeration.Mixed.Evaluation.Query

@[expose] public section

/-!
# The observable parameters of a weighted mixed search
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer GI.Primitive
open GI.Position.Batches.Mixed.Vector.Enumeration


variable {α : Type} {Γ : Context α} {x : α → Cell} {s : α → Scales}

private theorem values {B : α → Cover.Board} {f : ∀ i, (B i).X → ℕ}
    (h : Word Γ (fun i => Codec.nat.list.put ((B i).d.points.map (f i)))) :
    Selector.Values Γ B f := by
  apply h.congr
  intro i
  change _ = Codec.nat.list.put (List.ofFn (f i ∘ (B i).slot))
  rw [List.ofFn_eq_map,← Ordered.listing (B i).d,List.map_map]

namespace EnumerationPrices

variable (p : EnumerationPrices Γ x s) (r : Roster Γ x)
include p r

theorem widths : Selector.Values Γ (fun i => (x i).board)
    (fun i => (p.valid i).guide.width) := by
  apply Selector.Values.make r.positions
  apply (Selector.maximum (Num.const _ 1) (Cap.log_num p.width)).congr
  intro z
  rw [(x z.1).localOrder]
  rfl

theorem masks : Num Γ (fun i => 2^(x i).size) := by
  obtain ⟨_,h,le⟩ := p.reserve
  exact (Cap.capped h r.positions).congr fun i =>
    min_eq_right ((p.valid i).positions.trans (le i))

theorem counters : Prime.Rates Γ (fun i => (p.valid i).job) := by
  obtain ⟨_,hc,le⟩ := p.reserve
  have t : Num Γ (fun i => (x i).base.t) :=
    p.depth.add ((GI.RAM.Quartic.Binary.log (GI.RAM.Quartic.Binary.ofNum r.positions)).add
      (Num.const _ 1))
  refine ⟨t,(Cap.capped hc t).congr fun i => min_eq_right ((p.valid i).cutoff.trans (le i)),
    p.masks r,⟨_,hc,fun i => (p.valid i).clock.trans (le i)⟩,?_⟩
  intro β Δ e k he z g v
  let q := fun i => (p.valid (e i)).query (z i) (g i)
  have a : Selector.Values Γ (fun i => (x i).board)
      (fun i y => ((x i).v ((x i).R.domain.anchor y)).val) := values r.anchors
  have h : Selector.Known Δ (fun i => (q i).toPath) :=
    ⟨r.positions.pull e k he,v.count,a.pull e k he,values v.marks,(p.widths r).pull e k he⟩
  right
  refine ⟨fun i => Option.some_ne_none _,?_⟩
  exact Selector.select (q := q) h
    ((((Num.const Γ 2).mul p.scale).add (Num.const Γ 2)).pull e k he)
    ((p.masks r).pull e k he) (Word.pull r.onPositions e k he)

end EnumerationPrices
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM
