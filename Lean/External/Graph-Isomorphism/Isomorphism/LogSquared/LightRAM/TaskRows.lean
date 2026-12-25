module

public import Isomorphism.LogSquared.LightRAM.Faithful
public import Isomorphism.LogSquared.LightRAM.SourceRows

@[expose] public section

/-! # Supply the two ordered lists of endomorphisms in the converted problem -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

open PointBoard.Correction
attribute [local instance] Job.baseModule Job.baseTower

namespace Pure
variable {j : α → GI.RAM.Auxiliary.SingleExponential.Job}

abbrev left (j : GI.RAM.Auxiliary.SingleExponential.Job) := j.rows j.q.source
abbrev right (j : GI.RAM.Auxiliary.SingleExponential.Job) := j.rows j.q.target

abbrev Actions (Γ : Context α) (j : α → GI.RAM.Auxiliary.SingleExponential.Job) :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (g : ∀ i, (j (e i)).G) (s : ∀ i, Fin (j (e i)).q.n),
      Scan.Table Δ (fun i => (j (e i)).u (g i)) → Num Δ (fun i => (s i).val) →
        Word Δ (fun i => (j (e i)).row ((j (e i)).action (g i) (s i)))

end Pure

namespace ReadyTask

variable {t : α → Task} (h : ReadyTask aux Γ t)
include h

theorem inputs :
    Word Γ (fun i => Pure.left (t i).job) ∧ Word Γ (fun i => Pure.right (t i).job) := by
  let : ∀ i, Module (ZMod (t i).x.B.p) (End (t i).x.B.F (t i).x.N.V) :=
    fun i => (t i).endModule
  have op := FieldFirst.converted (fun i => (t i).x.N.b) h.visible.field h.visible.data.n
  exact ⟨op (fun i => (t i).rs) h.source,
    op (fun i => (t i).ts.map (t i).back) h.transported⟩

theorem fields (coeff : Pure.Coeff Γ (fun i => (t i).job))
    (act : Pure.Actions Γ (fun i => (t i).job)) : Converted Γ t :=
  ⟨h.multiplication coeff,h.inputs.1,h.inputs.2,
    fun e k he => coeff (e := e) ⟨k,he⟩,fun e k he => act (e := e) ⟨k,he⟩⟩

end ReadyTask

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
