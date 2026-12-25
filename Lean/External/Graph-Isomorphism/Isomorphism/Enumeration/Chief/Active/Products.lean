module

public import Isomorphism.Enumeration.Chief.Active.Probes

@[expose] public section

/-!
# Evaluating the projector equations

Matrix multiplication in the displayed prime-field coordinates
computes all products needed for the two elimination systems.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra Module

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)

variable (L : ∀ a, List (End (ZMod (p a)) (M a).V))
    (hL : Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests (L a)))

variable (T : ∀ a, End (ZMod (p a)) (M a).V)
    (ht : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (T a)))

include h hL ht

set_option maxHeartbeats 620000 in
theorem probeLeft : Word Γ (fun a =>
    Coeff.vector (L a ×ˢ (M a).coords.endomorphisms.tests) (fun z => z.2 (z.1 * T a))) := by
  let cs := fun a => (M a).coords.endomorphisms.tests
  let n := fun a => (L a).length
  let f := fun a (S : End (ZMod (p a)) (M a).V)
    (c : End (ZMod (p a)) (M a).V →ₗ[ZMod (p a)] ZMod (p a)) => c (S*T a)
  apply Operators.flatten L cs f h.endWidth
  apply Coeff.write_matrix (Elimination.count hL)
  let S := fun z : Σ a, Fin (n a) => (L z.1).get z.2
  have hs := Elimination.all_rows h.endWidth hL
  have w := h.liftFin n
  have hw := w.endMul S (fun z => T z.1) hs (ht.liftFin n)
  exact hw

set_option maxHeartbeats 620000 in
theorem probeDifference (X : ∀ a, End (ZMod (p a)) (M a).V)
    (hx : Word Γ (fun a => Elimination.row (M a).coords.endomorphisms.tests (X a))) :
    Word Γ (fun a => Coeff.vector (L a ×ˢ (M a).coords.endomorphisms.tests)
      (fun z => z.2 (T a * (X a * z.1 - z.1 * X a)))) := by
  let cs := fun a => (M a).coords.endomorphisms.tests
  let n := fun a => (L a).length
  let f := fun a (Y : End (ZMod (p a)) (M a).V)
    (c : End (ZMod (p a)) (M a).V →ₗ[ZMod (p a)] ZMod (p a)) => c (T a * (X a * Y - Y * X a))
  apply Operators.flatten L cs f h.endWidth
  apply Coeff.write_matrix (Elimination.count hL)
  let Y := fun z : Σ a, Fin (n a) => (L z.1).get z.2
  have hy := Elimination.all_rows h.endWidth hL
  have w := h.liftFin n
  have hu := w.endMul (fun z => X z.1) Y (hx.liftFin n) hy
  have hv := w.endMul Y (fun z => X z.1) hy (hx.liftFin n)
  exact w.endMul (fun z => T z.1) _ (ht.liftFin n) (Elimination.sub_row w.prime hu hv)

set_option maxHeartbeats 620000 in
theorem probeRight : Word Γ (fun a =>
    Coeff.vector (L a ×ˢ (L a ×ˢ (M a).coords.endomorphisms.tests))
      (fun z => z.2.2 (T a * (z.1 * z.2.1 - z.2.1 * z.1)))) := by
  let cs := fun a => L a ×ˢ (M a).coords.endomorphisms.tests
  let n := fun a => (L a).length
  let f := fun a (X : End (ZMod (p a)) (M a).V)
    (z : End (ZMod (p a)) (M a).V × (End (ZMod (p a)) (M a).V →ₗ[ZMod (p a)] ZMod (p a))) =>
      z.2 (T a * (X * z.1 - z.1 * X))
  have hc : Num Γ (fun a => (cs a).length) :=
    ((Elimination.count hL).mul h.endWidth).congr fun _ => by rw [List.length_product]
  apply Operators.flatten L cs f hc
  apply Coeff.write_matrix (Elimination.count hL)
  let X := fun z : Σ a, Fin (n a) => (L z.1).get z.2
  have hx := Elimination.all_rows h.endWidth hL
  have w := h.liftFin n
  have hw := w.probeDifference (fun z => L z.1) (hL.liftFin n)
    (fun z => T z.1) (ht.liftFin n) X hx
  exact hw

end GI.RAM.First.Quartic.Inflation.Affine.Data

end
