module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Cyclic
public import Isomorphism.SingleExponential.Auxiliary.Basis.Products
public import GITheory.Auxiliary.Projection.Action

@[expose] public section

/-!
# Visible subalgebras of row endomorphisms

A single matrix of basis images determines the multiplication table,
the action and all cyclic transport calculations. The output of
transport uses the original coefficient basis.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {m : α → ℕ} {C : ∀ i, Subalgebra (ZMod (p i)) (RowEnd (ZMod (p i)) (V i))}

structure Correction (Γ : Formula.Context α)
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i))
    (a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)) : Prop where
  space : Shown Γ b
  coeff : Map Γ a (fun i => rowEndBasis (b i)) (fun i => (C i).val.toLinearMap)

namespace Correction

variable {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)} (h : Correction Γ b a)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Correction Δ (fun i => b (e i)) (fun i => a (e i)) :=
  ⟨h.space.weaken f,h.coeff.weaken f⟩

theorem reindex (e : β → α) :
    Correction (Γ.reindex e) (fun i => b (e i)) (fun i => a (e i)) :=
  h.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem liftFin (k : α → ℕ) :
    Correction (Γ.bindFin k) (fun z => b z.1) (fun z => a z.1) :=
  ⟨h.space.liftFin k,h.coeff.liftFin k⟩

theorem visible : Nonunit.Visible Γ a :=
  restricted h.space.endRing (fun i => (C i).val) (fun _ => Subtype.val_injective) h.coeff

theorem includeValue (t : ∀ i, C i) (ht : Word Γ (fun i => vector (a i) (t i))) :
    Word Γ (fun i => vector (rowEndBasis (b i)) (t i).val) :=
  h.coeff.apply t ht

theorem restrictValue (t : ∀ i, C i)
    (ht : Word Γ (fun i => vector (rowEndBasis (b i)) (t i).val)) :
    Word Γ (fun i => vector (a i) (t i)) :=
  h.coeff.back (fun _ => Subtype.val_injective) t ht

theorem eval (t : ∀ i, C i) (ht : Word Γ (fun i => vector (a i) (t i)))
    (x : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Word Γ (fun i => vector (b i) ((t i).val.unop (x i))) :=
  h.space.eval _ (h.includeValue t ht) x hx

theorem cyclic (x : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Word Γ (fun i => matrix (b i) (cyclicRows (a i) (x i))) := by
  have c := h.liftFin m
  have hT := c.coeff.atBasis Sigma.snd (Num.finIndex Γ m)
  exact h.coeff.source.collect b (fun i => cyclicMap (ZMod (p i)) (C i) (x i))
    (c.space.eval (fun z => (a z.1 z.2).val) hT (fun z => x z.1) (hx.liftFin m))

theorem transport (x y : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) (y i))) :
    Word Γ (fun i => unitCode (a i)
      (GI.FiniteAlgebra.cyclicUnit (Double.Base.prime (p i)) (a i) (axes (b i)) (x i) (y i))) :=
  BasisRAM.cyclicUnit h.visible (fun i => axes (b i)) x y hx hy (h.cyclic x hx) (h.cyclic y hy)

end Correction

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
