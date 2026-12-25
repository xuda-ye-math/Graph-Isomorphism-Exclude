module

public import GIMachine.Quartic.Affine.Norm.Chain
public import GIMachine.Quartic.Affine.Norm.Digits

@[expose] public section

/-!
# The lift for a single prime

The embedded base-field input is powered in the top field. Binary
division forms the norm exponent and binary digit recovery gives the
last exponent. Neither field size occurs as a unary counter.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit.Visible

open Module GI.FiniteAlgebra Formula Elimination First.Image
open First.Quartic.Inflation.Solvable.Multiplicative

variable {α : Type} {Γ : Context α} {p e r : α → ℕ} [∀ a, Fact (p a).Prime]
    {L : α → Type} [∀ a, Field (L a)] [∀ a, DecidableEq (L a)] [∀ a, Finite (L a)]
    [∀ a, Algebra (ZMod (p a)) (L a)]
    {b : ∀ a, Basis (Fin (e a)) (ZMod (p a)) (L a)} (h : Visible Γ b)
    (roots : BinomialRoots) (hr : Num Γ r) (prime : ∀ a, (r a).Prime)

include h roots hr prime

theorem lift {K : α → Type} [∀ a, Field (K a)] [∀ a, Algebra (K a) (L a)]
    {N M : α → ℕ} (v : ∀ a, (K a)ˣ)
    (hv : Word Γ (fun a => unitWord (b a) (includeUnits (K a) (L a) (v a))))
    (hN : Word Γ (fun a => Binary.code (N a))) (hM : Word Γ (fun a => Binary.code (M a))) :
    Word Γ (fun a => unitWord (b a) (liftPrime (p a) (b a) (N a) (M a) (v a) (r a))) := by
  let x := fun a => primaryUnit (p a) (b a) (M a) (r a)
  let t := fun a => includeUnits (K a) (L a) (v a)
  let y := fun a => t a ^ complementAt (r a) (N a)
  let g := fun a => x a ^ (M a / N a)
  have D := h.unitData
  have hx := h.primary roots hr prime hM
  have hg := D.powerBinary x hx (Binary.div hM hN)
  have hr' := Binary.ofNum hr
  have hy := D.powerBinary t hv (Binary.complementAt hr' hN)
  have hd := D.digitLogBinary g y hg hy hr (Binary.exponentAt hr' hN) (fun a => (prime a).pos)
  have out := D.powerBinary x hx hd
  apply (Word.iteEq (Binary.dvd hr' hN) (Num.const Γ 1) out D.one).congr
  intro a
  simp only [bit_eq,liftPrime,x,g,y,t,map_pow]
  split <;> rfl

end GI.RAM.Quartic.Nonunit.Visible
