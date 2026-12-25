module

public import Isomorphism.SingleExponential.Ordinary.Pull
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Conjugation

@[expose] public section

/-!
# Materializing one original-cover coset from the shared chart

Each endpoint is read in the seed order. Only the representative
receives the right translation. The compression acts in the original
permutation domain and keeps that representative.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic
open GI.SingleExponential

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) {b : ℕ}
    (L : ∀ a, Job.Seed.Service b (w a) (Origin (w a)))
    (hc : Presented Γ u x w (fun a => (L a).chart))

include h

theorem ordinarySend (j : ∀ a, (w a).Row) (hj : Num Γ (fun a => (j a).val)) :
    Scan.Table Γ (fun a => u a ((w a).send (Origin (w a)) ((w a).index.symm (j a)))) :=
  Word.congr (h.position j hj) (fun a => by simp only [Origin,position_send])

include hc

theorem ordinaryAmbient (j k : ∀ a, (w a).Row)
    (hj : Num Γ (fun a => (j a).val)) (hk : Num Γ (fun a => (k a).val))
    (cell : Word Γ (fun a => Meet.tag ((L a).grid.cell (j a) (k a)))) :
    Word Γ (fun a => Solvable.reply (u a) ((L a).ambient (j a) (k a))) := by
  let f := fun a => (Loop (w a)).subtype
  let s := fun a => (w a).send (Origin (w a)) ((w a).index.symm (j a))
  let t := fun a => (w a).send (Origin (w a)) ((w a).index.symm (k a))
  let z := fun a => (L a).lifted (j a) (k a)
  have left := h.ordinarySend j hj
  have right := h.ordinarySend k hk
  have shift : Scan.Table Γ (fun a => u a ((s a)⁻¹ * t a)) :=
    Word.congr ((left.inv h.degree).mul right h.degree) fun a => by simp only [map_mul,map_inv]; rfl
  have raw := h.ordinaryLift L hc j k cell
  exact Solvable.shift u (fun a => (MulAut.conj (s a)⁻¹).toMonoidHom.comp (f a))
    (fun a => (s a)⁻¹ * t a) z h.degree shift (Induced.conjugate u f s h.degree left z raw)

theorem ordinaryCell (j k : ∀ a, (w a).Row)
    (hj : Num Γ (fun a => (j a).val)) (hk : Num Γ (fun a => (k a).val))
    (cell : Word Γ (fun a => Meet.tag ((L a).grid.cell (j a) (k a)))) :
    Word Γ (fun a => Solvable.reply (u a) ((L a).ordinaryEntry (j a) (k a))) := by
  let z := fun a => (L a).ambient (j a) (k a)
  let v := fun a => Nonprincipal.view (h.view a).some
  have hv (a) : (v a).act = u a := Nonprincipal.view_act (h.view a).some
  have hs : Word Γ (fun a => Solvable.reply (v a).act (z a)) :=
    (h.ordinaryAmbient L hc j k hj hk cell).congr fun a => by rw [hv]
  apply (Nonprincipal.shorten v z h.degree hs).congr
  intro a
  rw [hv]
  rfl

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
