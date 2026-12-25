module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Presented

@[expose] public section

/-!
# One projection with the retained and omitted labels specified

The full coefficient basis and the corrected units use the native
ring in either orientation. The side bit only controls which matrix
table is used for the enlarged cyclic space.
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
open GI.Faithful

namespace Display

variable {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (h : Display Γ P b c)

include h

theorem leftPoint (x : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Map Γ c b (fun i => (P i).leftPoint (ZMod (p i)) (x i)) := by
  refine ⟨h.read.target,h.read.source,(h.flip.point x hx).images.congr ?_⟩
  intro i
  simp only [columns_eq,Basis.map_apply]
  rfl

variable [∀ i, Finite (V i)] [∀ i, Finite (C i)]
    (x y : ∀ i, V i) (g : ∀ i, G i)
    (hx : Word Γ (fun i => vector (b i) (x i)))
    (hy : Word Γ (fun i => vector (b i) ((P i).ρ.act (g i)⁻¹ (y i))))
    (one : ∀ i, (P i).read (x i) = 1)
variable {H : ∀ i, Subgroup (G i)} [∀ i, (H i).Normal]
    (u : ∀ i, H i ≤ (B i).σ.ker) (l : ∀ i, List (H i))
    (top : ∀ i, listGroup (l i) = ⊤)
    (hl : Word Γ (fun i => matrix (rowEndBasis (b i))
      ((l i).map ((P i).ρ.over (ZMod (p i)) (u i)))))
include hx hl top

theorem projection (rev : Bool) :
    Map Γ (fun i => (standardBasis (c i)
      ((((P i).projected (u i) rev).D (x i)).restrictScalars (ZMod (p i))).toSubmodule).2) c
      (fun i => ((((P i).projected (u i) rev).D (x i)).restrictScalars (ZMod (p i))).toSubmodule.subtype) := by
  cases rev
  · exact h.kernel x hx (fun i => (P i).probe (u i)) (h.omitted u l top hl)
  have w := h.flip.omitted u l top hl
  let d := fun i => ((P i).flip.leftBasis (b i) ((c i).map (opLinearEquiv (ZMod (p i))))
    (u i) (l i) (top i)).2
  have e : Map Γ d b (fun i =>
      GI.Auxiliary.Projection.evaluate (algebraOver (ZMod (p i)) ((P i).flip.omitted (u i))) (x i)) :=
    ⟨w.coeff.source,w.space,w.cyclic x hx⟩
  exact Components.matching (h.leftPoint x hx) e _ (fun i => (P i).at_left _ (u i) (x i))

theorem unrestricted (rev : Bool) :
    Num Γ (fun i => bit (((P i).projected (u i) rev).D (x i) = ⊤)) :=
  (Components.topTest _ (h.projection x hx u l top hl rev)).congr fun i =>
    congrArg bit (propext (restricted_top (ZMod (p i)) _))

include hy in
theorem answer (rev : Bool) : Word Γ (fun i => unitCode (c i)
    ((P i).projectedReply (b i) (c i) (u i) (l i) (top i)
      (x i) (y i) (one i) (g i) rev).unit) := by
  cases rev
  · exact h.ask x y g hx hy one u l top hl
  exact h.askFlip x y g hx hy one u l top hl

end Display
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
