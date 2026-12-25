module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Raw
public import GIMachine.Quartic.Affine.Nonprincipal.View

@[expose] public section

/-!
# An exact encoded cell in the direct local table

The shift sends the row stabilizer back to the original group.
Shortening then uses the ambient point list and the original domain
membership procedure. This is the order used in `Seed.cell`.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra.Transport
open GI.RAM.Quartic

open GI.Quartic GI.FiniteAlgebra
open GI.Vector.Homogeneous.Terminal.Nonprincipal

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x)

variable (hs : ∀ a, (M a).action.Simple)
    (ho : ∀ a, ¬ Principal (M a).action (x a).f)
    (hw : Num Γ (fun a => workScale (d a)))
variable (i j : ∀ a, (w a).Row) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val))

include h hx hw hi hj

theorem directCell :
    Word Γ (fun a => Solvable.reply (u a)
      ((Rows.build (w a) (hs a) (ho a)).entry (i a) (j a))) := by
  let r := fun a => (w a).index.symm (i a)
  let c := fun a => (w a).index.symm (j a)
  let f := fun a => ((w a).labels.stabilizer (r a)).subtype
  let t := fun a => (w a).send (r a) (c a)
  let z := fun a => ((w a).directRow (hs a) (ho a) (r a)).raw (c a)
  let y := fun a => Dispatch.Result.shift (f a) (t a) (z a)
  let v := fun a => Nonprincipal.view (h.view a).some
  have hv (a) : (v a).act = u a := Nonprincipal.view_act (h.view a).some
  have h₁ := Solvable.shift (G := fun a => (M a).G)
    (H := fun a => (w a).labels.stabilizer (r a)) u f t z
    h.degree (h.rowSend i j hi hj) (h.rawRow hx hs ho hw i j hi hj)
  have h₂ : Word Γ (fun a => Solvable.reply (v a).act (y a)) :=
    h₁.congr (fun a => by rw [hv])
  apply (Nonprincipal.shorten v y h.degree h₂).congr
  intro a
  rw [hv,Rows.entry_eq]
  rfl

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Seed
