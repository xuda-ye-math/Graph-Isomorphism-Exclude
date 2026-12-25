module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Witness
public import Isomorphism.SingleExponential.Auxiliary.Operators.Algebra
public import GIReduce.Auxiliary.SingleExponential.Operators.Bases

@[expose] public section

/-!
# Ordered answers for both projections

The opposite action returns the inverse correction. Negating the
direction of multiplication takes one inversion in the supplied
coefficient table. No second group search is necessary.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM MulOpposite
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches GI.Auxiliary.Projection

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K G C V : α → Type} [∀ i, Field (K i)] [∀ i, Group (G i)] [∀ i, Ring (C i)]
    [∀ i, Algebra (K i) (C i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {B : ∀ i, Coefficients (K i) (G i) (C i)}
open GI.Auxiliary.Common

private theorem decode {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (a : Nonunit.Visible Γ c) (z : ∀ i, Option ((C i)ᵐᵒᵖ)ˣ)
    (hz : Word Γ (fun i => unitCode ((c i).map (opLinearEquiv (ZMod (p i)))) (z i))) :
    Word Γ (fun i => unitCode (c i) ((z i).map fun s => (back s)⁻¹)) := by
  apply by_unit hz
  · intro β e he
    exact (Word.bit _ false).congr fun i => by rw [he]; rfl
  intro β e t he ht
  have u := BasisRAM.inverse (a.weaken (Δ := Γ.reindex e) (e := e) ⟨id,fun _ _ => rfl⟩)
    (fun i => back (t i)) (ht.congr fun i => unop_vector (c (e i)) (t i).val)
  exact ((Word.bit _ true).append u).congr fun i => by rw [he]; rfl

namespace Display

variable {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (h : Display Γ P b c)
variable [∀ i, Finite (V i)] [∀ i, Finite (C i)]
    (x y : ∀ i, V i) (g : ∀ i, G i)
    (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) ((P i).ρ.act (g i)⁻¹ (y i))))
    (one : ∀ i, (P i).read (x i) = 1)

include h hx hy

theorem direct (two : ∀ i, (P i).read (y i) = 1) :
    Word Γ (fun i => unitCode (c i)
      ((P i).direct (b i) (c i) (x i) (y i) (one i) (two i) (g i)).unit) :=
  h.witness (fun i => (P i).bare) h.bare x y g hx hy one

variable {H : ∀ i, Subgroup (G i)} [∀ i, (H i).Normal]
    (u : ∀ i, H i ≤ (B i).σ.ker) (l : ∀ i, List (H i))
    (top : ∀ i, listGroup (l i) = ⊤)
    (hl : Word Γ (fun i => matrix (rowEndBasis (b i))
      ((l i).map ((P i).ρ.over (ZMod (p i)) (u i)))))
include hl

theorem ask : Word Γ (fun i => unitCode (c i)
    ((P i).ask (b i) (c i) (u i) (l i) (top i) (x i) (y i) (one i) (g i)).unit) :=
  h.witness (fun i => (P i).probe (u i)) (h.omitted u l top hl) x y g hx hy one

theorem askFlip : Word Γ (fun i => unitCode (c i)
    ((P i).askFlip (b i) (c i) (u i) (l i) (top i) (x i) (y i) (one i) (g i)).unit) := by
  let _ : ∀ i, Finite (C i)ᵐᵒᵖ := fun _ => Finite.of_injective unop unop_injective
  exact decode h.algebra _ (h.flip.ask x y g hx hy (fun i => congrArg op (one i)) u l top hl)

end Display
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
