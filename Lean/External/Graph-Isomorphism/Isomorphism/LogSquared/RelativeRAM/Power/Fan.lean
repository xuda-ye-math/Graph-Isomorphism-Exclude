module

public import Isomorphism.LogSquared.RelativeRAM.Power.Burst

@[expose] public section

/-! # Replay the full square and forget tags without further requests -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic

theorem with_header {y : α → Fiber} {n : α → ℕ} {ρ : ∀ i, RightAction (y i).H (Fin (n i))}
    {M : ∀ i, Cells (y i).H (n i)}
    (c : Word Γ (fun i => header (y i).D.base (ρ i)))
    (w : Word Γ (fun i => Focus.grid (y i).D.base (M i))) :
    Word Γ (fun i => (packet (y i).D.base (ρ i) (M i)).encode) := by
  apply (c.append w).congr
  intro i
  simp only [Graph.FirstPlans.Frame.Layers.packet,Tables.Packet.encode,header,
    First.Request.header,List.append_assoc]
  rw [← List.append_assoc (Codec.nat.put (columns (y i).D.base (ρ i)).length)]
  rfl

structure Tagged (Γ : Formula.Context α) (v : α → Burst) : Prop where
  data : Fields Γ (fun i => (v i).toLevel)
  labels : Word Γ (fun i => legend (v i).r)
  profile : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, (v (e i)).row, Num Δ (fun i => (a i).val) →
      Profile Δ (fun i => (v (e i)).tag (a i))

namespace Tagged
variable {v : α → Burst} (h : Tagged Γ v)
include h

theorem pairs : Batch.Pairs Γ (fun i a b => (v i).x.X.log ((v i).program a b))
    (fun i a b => (v i).x.result ((v i).program a b)) := by
  intro β Δ e port value a b ha hb
  have inc : Inclusion Γ Δ e := ⟨port,value⟩
  have k : TagData Δ (fun i => (v (e i)).tag (a i)) := ⟨h.data.pull inc,ha⟩
  exact k.arrow (h.profile inc a ha) b hb

theorem matrix : Plays Γ (fun i => (v i).x.X.log (v i).matrix)
    (fun i => (v i).word) := by
  apply (Plays.square h.data.count h.pairs).congr
  · exact fun i => (v i).trace.symm
  intro i
  rw [Burst.word,← Batch.packed_grid]
  simp only [Burst.cell]
  rfl

theorem fan : Plays Γ (fun i => (v i).x.X.log (v i).send)
    (fun i => Focus.grid (v i).x.D.base (v i).output) := by
  apply Plays.congr (h.matrix.finish (v := fun i => Focus.grid (v i).x.D.base (v i).next.forget) ?_)
    (fun i => (v i).log.symm)
    (fun i => congrArg (Focus.grid (v i).x.D.base) (v i).result.symm)
  intro β f w
  have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
  have k := h.data.pull inc
  have r : Fields (Γ.reindex f) (fun i => (v (f i)).next) :=
    ⟨k.phys,k.coord,with_header (y := fun i => (v (f i)).x) (ρ := fun i => (v (f i)).σ)
      (M := fun i => (v (f i)).rows) k.top w,h.labels.reindex f⟩
  exact r.forget

end Tagged

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
