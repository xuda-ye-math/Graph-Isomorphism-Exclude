module

public import Isomorphism.LogSquared.FrameRAM.CascadeBind
public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Vector

@[expose] public section

/-! # An indexed family of independent requests, including empty families -/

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
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Auxiliary.SingleExponential.Double
variable {n : α → ℕ}
    {s : (Σ i, Fin (n i)) → Script}
    {w : (Σ i, Fin (n i)) → Bits}

theorem atIndex {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) (y : ∀ i, Fin (n (e i))) (hy : Num Δ (fun i => (y i).val))
    (h : Stage (Γ.bindFin n) s w) :
    Plays Δ (fun i => s ⟨e i,y i⟩) (fun i => w ⟨e i,y i⟩) := by
  intro γ f a v b pre hw
  let u := fun i => ones ((y (f i)).val + 1)
  have k : Inclusion (Γ.bindFin n) ((Δ.reindex f).adjoin u) (fun i => ⟨e (f i),y (f i)⟩) :=
    ⟨Option.map inc.port,by rintro (_ | t) i; exact rfl; exact inc.value t (f i)⟩
  apply (((hy.reindex f).add (Num.const _ 1)).ones).letWord
  exact h k id pre (hw.pull id some (fun _ _ => rfl))

theorem vector (hn : Num Γ n) (h : Stage (Γ.bindFin n) s w) :
    Stage Γ (fun i => (List.finRange (n i)).flatMap fun t => s ⟨i,t⟩)
      (fun i => series fun t => w ⟨i,t⟩) := by
  intro β Δ e inc
  have cell : Batch.Cells Δ (n := n ∘ e) (fun i t => s ⟨e i,t⟩)
      (fun i t => Replay.wrap (w ⟨e i,t⟩)) := by
    intro γ Ω f z u y hy
    have j : Inclusion Γ Ω (e ∘ f) := ⟨z ∘ inc.port,fun t i =>
      (u (inc.port t) i).trans (inc.value t (f i))⟩
    exact (atIndex j y hy h).finish (fun _ v => Replay.wrapping v)
  apply (Plays.vector (hn.weaken inc) cell).congr (fun _ => rfl)
  intro i
  simp only [Function.comp_apply,series,Replay.receipts,List.length_ofFn,
    List.flatMap_def,List.map_ofFn]
  rw [List.ofFn_eq_map]
  rfl
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
