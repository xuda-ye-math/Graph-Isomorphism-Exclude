module

public import Isomorphism.LogSquared.RelativeRAM.Power.Enter

@[expose] public section

/-! # Transport between two tags or report an empty coset -/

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

namespace Tag
variable (t : Tag) (b : t.row)
abbrev arrow := Star.arrow t.x.D.base (port t.x) t.x.relations t.x.rel_exact t.p t.a
  t.fixed t.c t.S b
abbrev attempt := Relay.send t.x (t.arrow b)

theorem miss (no : t.choice t.a b = none) : t.attempt b = .done none := by
  unfold attempt arrow Star.arrow
  rw [show transporter t.x.D.base t.σ t.a b = none from no]
  rfl

theorem hit (y : t.x.Coset) (ok : t.choice t.a b = some y) : t.attempt b = t.send y.rep := by
  unfold attempt arrow Star.arrow
  rw [show transporter t.x.D.base t.σ t.a b = some y from ok]

end Tag

variable {t : α → Tag}
theorem TagData.arrow (h : TagData Γ t) (p : Profile Γ t)
    (b : ∀ i, (t i).row) (hb : Num Γ (fun i => (b i).val)) :
    Plays Γ (fun i => (t i).x.X.log ((t i).attempt (b i)))
      (fun i => (t i).x.result ((t i).attempt (b i))) := by
  have w := h.data.choice (fun i => (t i).a) b h.point hb
  apply Plays.option (RelativeRun.empty (x := fun i => (t i).x)
    (fun i => (t i).choice (t i).a (b i)) w)
  · intro β e no
    apply (Plays.done (Word.bit (Γ.reindex e) false)).congr
    · intro i
      rw [Tag.miss _ _ (no i)]
      rfl
    intro i
    rw [Tag.miss _ _ (no i)]
    rfl
  intro β e y yes
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  exact ((h.pull inc).enter (fun i => b (e i)) (hb.reindex e) y yes (p.pull inc)).congr
    (fun i => congrArg (t (e i)).x.X.log ((t (e i)).hit _ _ (yes i)).symm)
    (fun i => congrArg (t (e i)).x.result ((t (e i)).hit _ _ (yes i)).symm)

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
