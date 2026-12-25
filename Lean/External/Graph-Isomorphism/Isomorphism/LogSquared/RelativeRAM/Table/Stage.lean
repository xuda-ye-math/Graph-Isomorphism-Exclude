module

public import Isomorphism.LogSquared.RelativeRAM.Table.Labels

@[expose] public section

/-! # Assembling the parent matrix from its ordered cells -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.Graph.FirstPlans.Frame.Layers (rowInput legend parentData header packet rows_eq parent_header)
variable {α : Type} {Γ : Formula.Context α} {x : α → Atlas} {z : ∀ i, (x i).Task}
    {b : ∀ i, (x i).Board (z i)}

variable {main : GI.CFSG} {r : Rates}

structure ContextData (Γ : Formula.Context α) (x : α → Atlas)
    (z : ∀ i, (x i).Task) : Prop where
  source : Source Γ x (fun i => (z i).t)
  wire : Physical Γ (fun i => (x i).X)
  degree : Num Γ (fun i => (x i).X.d)
  scale : Num Γ (fun i => (Scales.mk (x i).X.d).P)
  width : Num Γ (fun i => Wide.width (x i).X.d (x i).X.w)
  capacity : Num Γ (fun i => (x i).X.N)

theorem ContextData.pull (u : ContextData Γ x z)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    ContextData Δ (fun i => x (e i)) (fun i => z (e i)) :=
  ⟨u.source.pull inc,u.wire.pull inc,u.degree.weaken inc,u.scale.weaken inc,
    u.width.weaken inc,u.capacity.weaken inc⟩

def CellRuns (main : GI.CFSG) (r : Rates) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {x : α → Atlas} {z : ∀ i, (x i).Task},
    ContextData Γ x z → ∀ b : ∀ i, (x i).Board (z i),
    Word Γ (fun i => (b i).word) → ∀ h : ∀ i, 2 ≤ (b i).n,
    ∀ j k : ∀ i, Fin ((b i).arity (h i)), Num Γ (fun i => (j i).val) →
    Num Γ (fun i => (k i).val) →
    Plays Γ (fun i => (x i).X.log ((b i).pair main r (h i) (j i) (k i)))
      (fun i => (x i).self.result ((b i).pair main r (h i) (j i) (k i)))

theorem stage (run : CellRuns main r) (data : ContextData Γ x z)
    (input : Word Γ (fun i => (b i).word)) (h : ∀ i, 2 ≤ (b i).n) :
    Plays Γ (fun i => (x i).X.log ((b i).stage main r (h i)))
      (fun i => ((b i).rise main r (h i)).word) := by
  let q := fun i => (b i).pair main r (h i)
  have cell : Batch.Pairs Γ (fun i j k => (x i).X.log (q i j k))
      (fun i j k => (x i).self.result (q i j k)) := by
    intro β Δ f addr he j k hj hk
    exact run (data.pull (e := f) ⟨addr,he⟩)
      (fun i => b (f i)) (input.pull f addr he) (fun i => h (f i)) j k hj hk
  have m := Atlas.Board.count (b := b) input h
  have col := Atlas.Board.induced (b := b) input h
  have raw := Sweep.grid (x := fun i => (x i).X) m (fun i => (x i).E.base) q cell
  apply raw.finish
  intro β f grid
  apply ((col.reindex f).append grid).congr
  intro i
  simp only [Atlas.Board.word,Atlas.Board.table,Atlas.Board.rise,Graph.FirstPlans.Frame.Layers.packet,Function.comp_apply,Tables.Packet.encode,
    header,First.Request.header,List.append_assoc]
  rw [← List.append_assoc (Codec.nat.put
    (Graph.FirstPlans.Frame.Layers.columns (x (f i)).E.base ((b (f i)).upper (h (f i)))).length)]
  rfl

end GI.LogSquared.Wide.Wire.RelativeRun
end
