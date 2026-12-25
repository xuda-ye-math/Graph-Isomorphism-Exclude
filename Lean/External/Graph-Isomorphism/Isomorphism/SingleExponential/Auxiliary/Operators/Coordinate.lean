module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Operators
public import Isomorphism.SingleExponential.Auxiliary.Basis.Specified
public import GIReduce.Auxiliary.SingleExponential.Operators.Specified
public import GIReduce.Auxiliary.SingleExponential.Operators.Generators

@[expose] public section

/-!
# Visible tables for both coefficient actions

Native fields use prime coordinates throughout. Reversing a test
only interchanges the two action tables and reverses multiplication.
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

structure Display (Γ : Formula.Context α) (P : ∀ i, Anchor (B i) (V i))
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i))
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)) : Prop where
  algebra : Nonunit.Visible Γ c
  read : Map Γ b c (fun i => (P i).read.restrictScalars (ZMod (p i)))
  post : Map Γ c (fun i => rowEndBasis (b i))
    (fun i => (actionOver (ZMod (p i)) (P i).post).toLinearMap)
  pre : Map Γ (fun i => (c i).map (opLinearEquiv (ZMod (p i)))) (fun i => rowEndBasis (b i))
    (fun i => (actionOver (ZMod (p i)) (P i).pre).toLinearMap)

namespace Display

variable {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (h : Display Γ P b c)

include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Display Δ (fun i => P (e i)) (fun i => b (e i)) (fun i => c (e i)) :=
  ⟨h.algebra.weaken f,h.read.weaken f,h.post.weaken f,h.pre.weaken f⟩

theorem flip : Display Γ (fun i => (P i).flip) b
    (fun i => (c i).map (opLinearEquiv (ZMod (p i)))) := by
  refine ⟨opposite h.algebra,⟨h.read.source,h.pre.source,?_⟩,h.pre,
    ⟨⟨h.algebra.prime,h.algebra.size⟩,h.post.target,?_⟩⟩
  · apply h.read.source.collect
    exact ((h.read.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n)).congr
      fun z => (unop_vector (c z.1) _).symm
  apply h.post.images.congr
  intro i
  simp only [columns_eq,Basis.map_apply]
  rfl

theorem right : Correction Γ b (fun i =>
    (Rectangle.rangeBasis (actionOver (ZMod (p i)) (P i).post) (c i) (b i)).2) :=
  ⟨h.read.source,BasisRAM.range _ h.post⟩

theorem omitted [∀ i, Finite (V i)] {H : ∀ i, Subgroup (G i)}
    (u : ∀ i, H i ≤ (B i).σ.ker) (l : ∀ i, List (H i))
    (top : ∀ i, listGroup (l i) = ⊤)
    (hl : Word Γ (fun i => matrix (rowEndBasis (b i))
      ((l i).map ((P i).ρ.over (ZMod (p i)) (u i))))) :
    Correction Γ b (fun i =>
      ((P i).omittedBasis (u i) ((c i).map (opLinearEquiv (ZMod (p i)))) (b i) (l i) (top i)).2) := by
  have s := h.read.source
  have start : Word Γ (fun i => matrix (rowEndBasis (b i))
      ((P i).start (u i) ((c i).map (opLinearEquiv (ZMod (p i)))) (l i))) :=
    Elimination.append_rows h.pre.images hl
  exact ⟨s,s.endBasis.embedded _ _ (fun i => (P i).omitted_span _ _ _ _ (top i))
    (BasisRAM.close s.endRing _ start)⟩

end Display
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
