module

public import Isomorphism.LogSquared.RecoveryRAM.Correction
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Rendered

@[expose] public section

/-! # Inputs available before preparing a coordinate table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation GI.Faithful.Ordinary
open GI.Bound GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.Quartic
open scoped IsMulCommutative


structure ChartData (Γ : Formula.Context α) (y : α → ChiefJob) : Prop where
  degree : Num Γ (fun i => (y i).d)
  scale : Num Γ (fun i => (Scales.mk (y i).d).P)
  size : Num Γ (fun i => (y i).size)
  data : Affine.Data Γ (M := fun i => (y i).N) (fun i => (y i).act) (fun i => (y i).job)
  chain : Affine.ChiefScan.Survey Γ (M := fun i => (y i).N)
    (fun i => (y i).act) (fun i => (y i).D)

section
variable {y : α → ChiefJob}

theorem ChartData.pull (h : ChartData Γ y) {β : Type} {Δ : Formula.Context β}
    (e : β → α) (inc : Inclusion Γ Δ e) : ChartData Δ (fun i => y (e i)) :=
  ⟨h.degree.pull e inc.port inc.value,h.scale.pull e inc.port inc.value,
    h.size.pull e inc.port inc.value,h.data.pull e inc.port inc.value,
    h.chain.pull e inc.port inc.value⟩

def Renders : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ q : ∀ i, (y i).N.VectorPair,
      Word Γ (fun i => (y i).row (q i).source) →
      Word Γ (fun i => (y i).row (q i).target) →
      Affine.Terminal.Rendered Γ (fun i => (y i).act) (fun i => (y i).N.gens)
        (fun i => (y i).input (q i))

end

namespace ChartData
variable {y : α → ServiceJob} (h : ChartData Γ (fun i => (y i).toChart))
include h

variable (q : ∀ i, (y i).N.VectorPair)
    (hl : Word Γ (fun i => (y i).row (q i).source))
    (hr : Word Γ (fun i => (y i).row (q i).target))

include hl hr

theorem packet (render : Renders) :
    Word Γ (fun i => (((y i).input (q i)).packet (y i).T).encode) :=
  ((render (fun i => (y i).toChart) h q hl hr).display h.data.degree h.data.perms).congr fun i =>
    congrArg GI.Tables.Packet.encode (Affine.Terminal.display_eq (y i).view (y i).hg _)

theorem correct (hv : ∀ i, (y i).Valid)
    (hw : Word Γ (fun i => Solvable.reply (y i).T.action ((y i).output (q i)))) :
    Word Γ (fun i => Solvable.reply (y i).act ((y i).port.output ((y i).run (q i)))) := by
  have w := Affine.Scalar.finish h.data (fun i => (y i).view) (fun i => (y i).D.simple)
    q hl hr (fun i => (y i).output (q i))
    (hw.congr fun i => Affine.Seed.reply_eq (y i).view (y i).hg _)
    (fun i => (y i).projective (q i) (hv i)) (fun i => ((y i).good (q i) (hv i)).2)
  exact w.congr fun i => congrArg (Solvable.reply (y i).act) ((y i).result (q i))

end ChartData

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
