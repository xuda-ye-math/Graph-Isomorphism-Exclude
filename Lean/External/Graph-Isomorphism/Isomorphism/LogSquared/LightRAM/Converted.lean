module

public import Isomorphism.LogSquared.LightRAM.Prepared

@[expose] public section

/-! # Charge the pure calls on the active positions and retain the ambient output action -/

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

namespace ReadyTask

variable {t : α → Task}

structure Fields (Γ : Context α) (j : α → GI.RAM.Auxiliary.SingleExponential.Job) : Prop where
  algebra : Nonunit.Visible Γ (fun i => (j i).a)
  source : Word Γ (fun i => (j i).rows (j i).q.source)
  target : Word Γ (fun i => (j i).rows (j i).q.target)
  coeffAt : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (k j) i = Γ.val j (e i)) →
    ∀ (r : ∀ i, Fin (j (e i)).q.m) (s : ∀ i, Fin (j (e i)).q.n),
      Num Δ (fun i => (r i).val) → Num Δ (fun i => (s i).val) →
        Word Δ (fun i => (j (e i)).row ((j (e i)).coefficient (r i) (s i)))
  actionAt : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (k j) i = Γ.val j (e i)) →
    ∀ (g : ∀ i, (j (e i)).G) (s : ∀ i, Fin (j (e i)).q.n),
      Scan.Table Δ (fun i => (j (e i)).u (g i)) → Num Δ (fun i => (s i).val) →
        Word Δ (fun i => (j (e i)).row ((j (e i)).action (g i) (s i)))

abbrev Converted (Γ : Context α) (t : α → Task) := Fields Γ (fun i => (t i).job)

theorem access (h : ReadyTask aux Γ t) (a : Converted Γ t)
    (hd : Num Γ (fun i => (t i).job.degree))
    (hb : ∃ b : α → ℕ, Num Γ b ∧ ∀ i, 2 ^ (t i).job.degree ≤ b i)
    (hg : PermList Γ (fun i => (t i).gens.map (t i).job.numberedAction)) :
    GI.RAM.Auxiliary.SingleExponential.Access Γ (fun i => (t i).job) :=
  ⟨h.size,hd,hb,h.generators,hg,a.algebra,
    h.visible.field.size.mul (h.visible.data.n.mul h.visible.data.n),a.source,
    a.target,a.coeffAt,a.actionAt⟩

end ReadyTask

def Conversion (aux : Solver) : Prop :=
  ∀ {α : Type} {Γ : Context α} {t : α → Task}, ReadyTask aux Γ t → ReadyTask.Converted Γ t

namespace Display
variable {s : α → Slice} (h : Display aux Γ s)
include h

theorem access (f : Conversion aux) :
    GI.RAM.Auxiliary.SingleExponential.Access (Γ.bindFin fun i => (s i).reps.length)
      (fun z => ((s z.1).request ((s z.1).reps.get z.2)).job) := by
  let m := fun i => (s i).reps.length
  have u := Letters.slots (b := fun i => (s i).b) h.visible h.shown
  obtain ⟨b,hb,le⟩ := h.visible.exposed.budget
  apply h.requests.access (f h.requests) (u.count.liftFin m) _ (Word.liftFin h.numbered m)
  refine ⟨_,hb.liftFin m,fun z => Nat.le_trans (Nat.pow_le_pow_right (by decide) ?_)
    (le z.1)⟩
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

end Display

theorem Prepared.answer {c : α → Comparison} (h : Prepared Γ c aux)
    (hp : Physical aux) (f : Conversion aux) :
    Word Γ (fun i => (c i).wire) :=
  h.assemble (hp (h.display.access f))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
