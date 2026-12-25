module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Coordinate
public import Isomorphism.SingleExponential.Auxiliary.Components.Preimage
public import GITheory.Auxiliary.SingleExponential.Operators.Evaluation

@[expose] public section

/-!
# Computing the full singular kernel and the fullness bit

Both maps defining the preimage are evaluations. The rank comparison
uses prime coordinates so it detects proper algebras even when their
unit groups exhaust the ambient units.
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

namespace Display

variable {P : ∀ i, Anchor (B i) (V i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (h : Display Γ P b c)
include h

theorem bare : Correction Γ b (fun i => (standardBasis (rowEndBasis (b i))
    (algebraOver (ZMod (p i)) (P i).bare.E).toSubmodule).2) := by
  refine ⟨h.read.source,Components.reduced h.pre.target _ _ ?_ h.pre.images⟩
  intro i
  let f := actionOver (ZMod (p i)) (P i).pre
  let a := (c i).map (opLinearEquiv (ZMod (p i)))
  change rowSpan _ (Rectangle.imageRows f a) =
    (algebraOver (ZMod (p i)) (P i).pre.range).toSubmodule
  rw [over_range,Rectangle.image_span]

variable (x : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i)))
include hx

theorem point : Map Γ c b (fun i => (P i).point (ZMod (p i)) (x i)) := by
  refine ⟨h.post.source,h.read.source,h.post.source.collect _ _ ?_⟩
  exact (h.read.source.liftFin m).eval _
    ((h.post.liftFin m).atBasis Sigma.snd (Num.finIndex Γ m))
    (fun z => x z.1) (hx.liftFin m)

variable {r : α → ℕ} (T : ∀ i, Probe (P i))
    {d : ∀ i, Basis (Fin (r i)) (ZMod (p i)) (algebraOver (ZMod (p i)) (T i).E)}
    (w : Correction Γ b d)
include w

theorem kernel :
    Map Γ (fun i => (standardBasis (c i)
      (((T i).algebra (x i)).restrictScalars (ZMod (p i))).toSubmodule).2) c
      (fun i => (((T i).algebra (x i)).restrictScalars (ZMod (p i))).toSubmodule.subtype) := by
  have u : Map Γ d b (fun i => evaluate (algebraOver (ZMod (p i)) (T i).E) (x i)) :=
    ⟨w.coeff.source,w.space,w.cyclic x hx⟩
  exact Components.matching (h.point x hx) u _ (fun i => (T i).at_source _ (x i))

theorem full : Num Γ (fun i => bit ((T i).algebra (x i) = ⊤)) :=
  (Components.topTest _ (h.kernel x hx T w)).congr fun i =>
    congrArg bit (propext (restricted_top (ZMod (p i)) ((T i).algebra (x i))))

end Display
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
