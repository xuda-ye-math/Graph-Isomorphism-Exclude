module

public import Isomorphism.LogSquared.LightRAM.Algebra

@[expose] public section

/-! # Recover the original coefficient action by evaluation at the identity -/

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

theorem Task.coeffFaithful (t : Task) (hf : t.x.faithful) :
    Function.Injective t.job.rep := by
  intro a b h
  apply hf
  apply LinearMap.ext
  intro v
  have e := DFunLike.congr_fun h (LinearMap.id : End t.x.B.F t.x.N.V)
  exact DFunLike.congr_fun e v

namespace ReadyTask

variable {t : α → Task} (h : ReadyTask aux Γ t)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    ReadyTask aux Δ (t ∘ e) :=
  ⟨h.visible.pull e k he,h.source.pull e k he,h.target.pull e k he,
    Word.pull h.tail e k he,h.size.pull e k he,Word.pull h.generators e k he⟩

abbrev Exposed (Γ : Context α) (j : α → GI.RAM.Auxiliary.SingleExponential.Job) :=
  Nonunit.Visible Γ (fun i => (j i).a)

theorem multiplication (hcol : Pure.Coeff Γ (fun i => (t i).job)) :
    Exposed Γ (fun i => (t i).job) :=
  Pure.algebra (j := fun i => (t i).job) h.visible.field.prime
    (h.visible.field.size.mul h.visible.data.m)
    (h.visible.field.size.mul (h.visible.data.n.mul h.visible.data.n))
    (fun i => (t i).coeffFaithful (h.visible.valid i).faithful) hcol

end ReadyTask

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
