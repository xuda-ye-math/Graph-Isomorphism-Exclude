module

public import Isomorphism.LogSquared.RecoveryRAM.Final

@[expose] public section

/-! # Data retained after a chain of restrictions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic
open ProjectedPlay
open GI.RAM.First.Quartic.Inflation.Affine.Induced


structure Known (Γ : Formula.Context α) (b : α → Board) : Prop where
  data : Affine.Data Γ (M := fun i => (b i).N) (fun i => (b i).act) (fun i => (b i).x)
  last : Affine.Principal.Recorded Γ (M := fun i => (b i).N)
    (fun i => (b i).act) (fun i => (b i).C)
  valid : ∀ i, (b i).child.Valid
  tables : Sweep.TablesPlay Γ (fun i => (b i).port)
  layout : GI.Quartic.OrdinaryRAM.TableLocal.Given Γ (fun i => (b i).T) (fun i => (b i).split)
  seen : ∀ i, (b i).Exchanges
  pairs : Runs Γ (fun i => (b i).child)

namespace Known
variable {b : α → Board} (h : Known Γ b)
include h

theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (inc : Inclusion Γ Δ e) :
    Known Δ (fun i => b (e i)) where
  data := h.data.pull e inc.port inc.value
  last := h.last.pull e inc.port inc.value
  valid i := h.valid (e i)
  tables := Sweep.TablesPlay.pull (Γ := Γ) (x := fun i => (b i).port) h.tables e inc
  layout := h.layout.pull e inc.port inc.value
  seen i := h.seen (e i)
  pairs := fun f r => h.pairs (e ∘ f)
    ⟨r.port ∘ inc.port,fun j i => (r.value _ _).trans (inc.value j (f i))⟩

theorem reindex {β : Type} (e : β → α) : Known (Γ.reindex e) (fun i => b (e i)) :=
  h.pull e ⟨id,fun _ _ => rfl⟩

theorem child : PairData Γ (fun i => (b i).child) :=
  ⟨h.last.child,h.valid,h.pairs⟩

theorem length : Num Γ (fun i => (b i).C.reps.length) :=
  Affine.Induced.count h.data (fun i => (b i).view) h.last

end Known

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
