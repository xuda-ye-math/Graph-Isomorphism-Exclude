module

public import Isomorphism.LogSquared.RelativeRAM.Power.Leaf

@[expose] public section

/-! # Obtaining the ordered child list from the actual stabilizer columns -/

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
open GI.RAM.First.Blocks.Greedy

namespace Visit
variable (v : Visit)

abbrev stab := Layer.stabilizerList v.x.D.base v.σ v.a
abbrev act := (v.p.children v.a).action
abbrev action := v.x.D.base.action.comp (v.σ.stabilizer v.a).subtype
abbrev scan (n : ℕ) := Tables.Image.list v.act v.stab n

end Visit

variable {v : α → Visit}

theorem from_scan (wire : Physical Γ (fun i => (v i).x.X))
    (k : Coordinates Γ (fun i => (v i).x)) (raw : Word Γ (fun i => (v i).raw.encode))
    {V : α → ℕ} (hn : Num Γ V) (he : ∀ i, (v i).scan (V i) = some (v i).l) :
    Selected Γ v := by
  let y := fun i => source (v i).raw
  have w : Word Γ (fun i => (y i).wire) := raw
  have q : Num Γ (fun i => ((v i).p.children (v i).a).points.length) := arity_num w
  have data : Word Γ (fun i => (v i).raw.encode ++ []) :=
    raw.congr fun _ => (List.append_nil _).symm
  have columns := TablesRun.strip_header (p := fun i => (v i).raw.stabilizers)
    k.size q (Adjusted.header_word data)
  have batch : Scan.Batch Γ (fun i => (v i).l.map
      ((v i).action.prod (v i).act.toPerm)) := by
    apply Word.congr (Scan.optional_result k.size q hn columns).batch
    intro i
    let a := v i
    change (Tables.Packet.columnCodec _ _).list.put
      ((Scan.state (a.stab.map (a.action.prod a.act.toPerm)) (V i) (V i)).getD []) = _
    rw [Scan.state_eq,show Tables.Image.list a.act a.stab (V i) = some a.l from he i]
    rfl
  refine ⟨wire,k,raw,Word.congr (First.Direct.Extension.right k.size q batch) ?_⟩
  intro i
  dsimp only
  erw [List.map_map]
  rfl

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
