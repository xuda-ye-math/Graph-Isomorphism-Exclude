module

public import Isomorphism.LogSquared.CoordinateRAM.PointRectangleResult
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Local.Size
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-! # A visible intersection service on one faithful prefix action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.RAM.QuarticProjection
open GI.Position.Batches.Coupling GI.Tables.Subset
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

namespace PrefixRead

variable {T : α → Type} [∀ i, Group (T i)] {n : α → ℕ}
    {U : ∀ i, T i →* Perm (n i)} {F : ∀ i, ∀ p : Pair (T i), p.Reply}

structure Service (Γ : Formula.Context α) (U : ∀ i, T i →* Perm (n i))
    (F : ∀ i, ∀ p : Pair (T i), p.Reply) : Prop where
  width : Num Γ n
  faithful : ∀ i, Function.Injective (U i)
  request : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ q : ∀ i, Pair (T (e i)),
      Word Δ (fun i => Pullback.coset (U (e i)) (q i).left) →
      Word Δ (fun i => Pullback.coset (U (e i)) (q i).right) →
      Word Δ (fun i => Solvable.reply (U (e i)) (F (e i) (q i)).answer)

namespace Service
variable (h : Service Γ U F)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (j : Inclusion Γ Δ e) :
    Service Δ (fun i => U (e i)) (fun i => F (e i)) where
  width := h.width.weaken j
  faithful i := h.faithful (e i)
  request {_} {_} {f} inc := h.request (e := e ∘ f)
    ⟨inc.port ∘ j.port,fun z i => (inc.value (j.port z) i).trans (j.value z (f i))⟩

theorem step (a b : ∀ i, Tables.Subset.Result (T i))
    (u : Word Γ (fun i => Solvable.reply (U i) (a i)))
    (v : Word Γ (fun i => Solvable.reply (U i) (b i))) :
    Word Γ (fun i => Solvable.reply (U i) ((meet (a i) (b i)).run (F i))) := by
  let q := fun i => Pair.mk ((a i).getD ⟨[],1⟩) ((b i).getD ⟨[],1⟩)
  have both := h.request (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ q
    (Pullback.content U a h.width u) (Pullback.content U b h.width v)
  apply (u.iteTop (v.iteTop both (Word.bit _ false)) (Word.bit _ false)).congr
  intro i
  dsimp only [q]
  cases (a i) <;> cases (b i) <;> rfl

end Service

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
