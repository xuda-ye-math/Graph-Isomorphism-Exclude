module

public import Isomorphism.LogSquared.PowerRAM.Profile

@[expose] public section

/-! # Run the subgroup solver on the restricted child square -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.PowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.FactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic

namespace Tag
variable (t : Tag) (g : t.x.H)
abbrev answer := t.x.X.output (t.sub g).solve
abbrev restored := Star.restore (σ := t.σ) (a := t.a) t.x.D.base g (t.answer g)
abbrev enter := Star.enter t.x.D.base (port t.x) [] (Factors.empty t.x.D) t.p t.a
  (Factors.kernel t.x.D t.ρ) t.c g t.S
abbrev send := Relay.send t.x (t.enter g)

theorem trace : t.x.X.log (t.send g) =
    t.x.X.log (t.window g).matrix ++ t.x.X.log (t.sub g).solve := by
  unfold send enter Star.enter
  rw [Relay.log,Relay.log]
  exact congrArg (List.append _) (List.append_nil _)

theorem result : t.x.X.output (t.send g) = t.restored g := by
  unfold send enter Star.enter
  rw [Relay.output,Relay.output]
  rfl

end Tag

variable {t : α → Tag}
namespace TagData
variable (h : TagData Γ t)
include h
variable (b : ∀ i, (t i).row) (hb : Num Γ (fun i => (b i).val))
    (y : ∀ i, (t i).x.Coset) (ok : ∀ i, (t i).choice (t i).a (b i) = some (y i))
include hb ok

theorem enter (p : Profile Γ t) :
    Plays Γ (fun i => (t i).x.X.log ((t i).send (y i).rep))
      (fun i => (t i).x.result ((t i).send (y i).rep)) := by
  let g := fun i => (y i).rep
  have k := h.window g (h.shift b hb y ok)
  have c := h.columns_child b hb y ok
  have r := k.matrix.bind (r := fun i => (t i).x.X.log ((t i).sub (g i)).solve)
    (v := fun i => (t i).y.reply ((t i).answer (g i))) (by
      intro β f w
      have inc : Inclusion Γ (Γ.reindex f) f := ⟨id,fun _ _ => rfl⟩
      exact ((h.pull inc).desc (p.pull inc) (Word.reindex c f)
        (fun i => (t (f i)).rows (g (f i))) w).solve)
  apply Plays.congr (r.finish (v := fun i => (t i).x.reply ((t i).restored (g i))) ?_)
    (fun i => ((t i).trace (g i)).symm)
    (fun i => congrArg (t i).x.reply ((t i).result (g i)).symm)
  intro β f w
  exact (k.cut.pull (e := f) (Δ := Γ.reindex f) ⟨id,fun _ _ => rfl⟩).restore
    (fun i => (t (f i)).answer (g (f i))) w

end TagData

end GI.LogSquared.Wide.Wire.PowerPlay
end
