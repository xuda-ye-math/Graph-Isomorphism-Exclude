module

public import Isomorphism.SingleExponential.Auxiliary.Linearization.Bimodule

@[expose] public section

/-!
# Displaying the augmented action

The first block is the coefficient algebra with its two regular
actions. The second is the given bimodule. Their ordered sum has
the coordinate projection and the distinguished point over one.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Radical BasisRAM

structure Augments {F R V : Type} [Field F] [Ring R] [Algebra F R]
    [AddCommGroup V] [Module F V] {C : Subalgebra F R}
    (E : Actions F C C V) (A : Augmented C (↥C × V)) : Prop where
  proj : A.proj = LinearMap.fst F C V
  point : A.point = (1,0)
  left : ∀ c x, A.left c x = (c*x.1,E.left c x.2)
  right : ∀ c x, A.post c x = (x.1*c,E.post c x.2)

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

variable (A : ∀ i, Augmented (C i) (↥(C i) × V i))
    (a : ∀ i, Augments (E i) (A i))
include a

theorem leftProduct (x : ∀ i, C i) (hx : Word Γ (fun i => vector (c i) (x i))) :
    Map Γ (fun i => productBasis (c i) (v i))
      (fun i => productBasis (c i) (v i)) (fun i => (A i).left (x i)) := by
  let d := fun i => m i+n i
  refine ⟨h.space,h.space,h.space.collect _ _ ?_⟩
  have b := (h.space.liftFin d).entry Sigma.snd (Num.finIndex Γ d)
  obtain ⟨hd,hy⟩ := Product.split (h.inclusion.source.liftFin d) b
  have ha := hx.liftFin d
  have y := ((h.leftAt x hx).liftFin d).apply _ hy
  have r := Product.pair ((h.baseRing.liftFin d).mul _ _ ha hd) y
  exact r.congr fun z => congrArg (vector (productBasis (c z.1) (v z.1)))
    ((a z.1).left (x z.1) (productBasis (c z.1) (v z.1) z.2)).symm

theorem rightProduct (x : ∀ i, C i) (hx : Word Γ (fun i => vector (c i) (x i))) :
    Map Γ (fun i => productBasis (c i) (v i))
      (fun i => productBasis (c i) (v i)) (fun i => (A i).post (x i)) := by
  let d := fun i => m i+n i
  refine ⟨h.space,h.space,h.space.collect _ _ ?_⟩
  have b := (h.space.liftFin d).entry Sigma.snd (Num.finIndex Γ d)
  obtain ⟨hd,hy⟩ := Product.split (h.inclusion.source.liftFin d) b
  have ha := hx.liftFin d
  have y := ((h.rightAt x hx).liftFin d).apply _ hy
  have r := Product.pair ((h.baseRing.liftFin d).mul _ _ hd ha) y
  exact r.congr fun z => congrArg (vector (productBasis (c z.1) (v z.1)))
    ((a z.1).right (x z.1) (productBasis (c z.1) (v z.1) z.2)).symm

theorem augmented : Seen Γ A (fun i => productBasis (c i) (v i)) c w := by
  refine ⟨h.ring,h.inclusion,?_,?_,?_,?_⟩
  · have e : (fun i => (A i).proj) = (fun i => LinearMap.fst (ZMod (p i)) (C i) (V i)) :=
      funext (fun i => (a i).proj)
    rw [e]
    exact Product.fst h.inclusion.source h.layer
  · exact h.point.congr fun i => congrArg (vector (productBasis (c i) (v i))) (a i).point.symm
  · have b := h.inclusion.source
    refine ⟨b,h.space.linear h.space,b.collect _ _ ?_⟩
    exact ((h.liftFin m).leftProduct (fun z => A z.1) (fun z => a z.1)
      (fun z => c z.1 z.2) ((b.liftFin m).entry Sigma.snd (Num.finIndex Γ m))).packed
  · have b := h.inclusion.source
    refine ⟨b,h.space.linear h.space,b.collect _ _ ?_⟩
    exact ((h.liftFin m).rightProduct (fun z => A z.1) (fun z => a z.1)
      (fun z => c z.1 z.2) ((b.liftFin m).entry Sigma.snd (Num.finIndex Γ m))).packed

end Bimodule

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
