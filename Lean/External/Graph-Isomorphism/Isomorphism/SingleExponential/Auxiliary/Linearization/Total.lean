module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Bimodule

@[expose] public section

/-!
# A linear map from the coefficient twist and the affine part

The residue acts on the first coordinate by conjugation.
The new first coordinate multiplies the translation vector in
the second coordinate. All operations use the original ordered bases.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Radical BasisRAM

namespace Bimodule

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n m l : α → ℕ} [∀ i, Fact (p i).Prime]
    {R V : α → Type} [∀ i, Ring (R i)] [∀ i, Algebra (ZMod (p i)) (R i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {C : ∀ i, Subalgebra (ZMod (p i)) (R i)}
    {E : ∀ i, Actions (ZMod (p i)) (C i) (C i) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {v : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (R i)}
    (h : Bimodule Γ E c v w)
include h

theorem twist (p₀ : ∀ i, (R i)ˣ)
    (hp : Word Γ (fun i => vector (w i) (p₀ i).val))
    (T : ∀ i, End (ZMod (p i)) (C i))
    (he : ∀ i x, (T i x).val = ((p₀ i)⁻¹).val * x.val * (p₀ i).val) :
    Map Γ c c T := by
  have b := h.inclusion.source
  refine ⟨b,b,b.collect c (fun i => T i) ?_⟩
  have inv := BasisRAM.inverse h.ring p₀ hp
  have e := h.ring.liftFin m
  have x := (h.inclusion.liftFin m).atBasis Sigma.snd (Num.finIndex Γ m)
  have d := e.mul _ _ (e.mul _ _ (inv.liftFin m) x) (hp.liftFin m)
  apply (h.inclusion.liftFin m).back (fun _ => Subtype.val_injective)
    (fun z => T z.1 (c z.1 z.2))
  exact d.congr fun z => congrArg (vector (w z.1)) (he z.1 _).symm

theorem total (T : ∀ i, End (ZMod (p i)) (C i)) (ht : Map Γ c c T)
    (D : ∀ i, End (ZMod (p i)) (V i)) (hd : Map Γ v v D)
    (t : ∀ i, V i) (hv : Word Γ (fun i => vector (v i) (t i)))
    (P : ∀ i, End (ZMod (p i)) (↥(C i) × V i))
    (he : ∀ i x, P i x = (T i x.1,D i x.2 + (E i).left (T i x.1) (t i))) :
    Map Γ (fun i => productBasis (c i) (v i))
      (fun i => productBasis (c i) (v i)) P := by
  let d := fun i => m i+n i
  refine ⟨h.space,h.space,h.space.collect _ _ ?_⟩
  have b := (h.space.liftFin d).entry Sigma.snd (Num.finIndex Γ d)
  obtain ⟨hx,hy⟩ := Product.split (h.inclusion.source.liftFin d) b
  have x := (ht.liftFin d).apply _ hx
  have y := (hd.liftFin d).apply _ hy
  have f := ((h.liftFin d).leftAt _ x).apply _ (hv.liftFin d)
  have r := Elimination.sub_row (h.ring.prime.liftFin d) y
    (Elimination.neg_row (h.ring.prime.liftFin d) f)
  apply (Product.pair x r).congr
  intro z
  rw [sub_neg_eq_add,he]

end Bimodule

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
