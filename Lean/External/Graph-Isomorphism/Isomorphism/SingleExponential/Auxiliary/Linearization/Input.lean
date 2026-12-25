module

public import GIReduce.Auxiliary.SingleExponential.Linearization.Basis
public import Isomorphism.SingleExponential.Auxiliary.Basis.Unpack
public import Isomorphism.SingleExponential.Auxiliary.Basis.Fiber

@[expose] public section

/-!
# A displayed augmented bimodule

The input retains both actions in the order of the coefficient
basis. It also displays the linear projection and the distinguished
point over one in the augmented space.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.LinearizationRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Radical BasisRAM

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n m l : α → ℕ} [∀ i, Fact (p i).Prime]
    {W U : α → Type} [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod (p i)) (U i)]
    {C : ∀ i, Subalgebra (ZMod (p i)) (W i)}

structure Seen (Γ : Formula.Context α)
    (A : ∀ i, Augmented (C i) (U i))
    (u : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (U i))
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i))
    (w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (W i)) : Prop where
  ring : Nonunit.Visible Γ w
  inclusion : Map Γ c w (fun i => (C i).val.toLinearMap)
  proj : Map Γ u c (fun i => (A i).proj)
  point : Word Γ (fun i => vector (u i) (A i).point)
  left : Map Γ c (fun i => EvaluationRAM.Rectangle.basis (u i) (u i))
    (fun i => (A i).left.toLinearMap)
  right : Map Γ c (fun i => EvaluationRAM.Rectangle.basis (u i) (u i))
    (fun i => (A i).postMap)

namespace Seen

variable
    {A : ∀ i, Augmented (C i) (U i)}
    {u : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (U i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {w : ∀ i, Basis (Fin (l i)) (ZMod (p i)) (W i)}
    (h : Seen Γ A u c w)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Seen Δ (fun j => A (e j)) (fun j => u (e j)) (fun j => c (e j)) (fun j => w (e j)) :=
  ⟨h.ring.weaken f,h.inclusion.weaken f,h.proj.weaken f,h.point.weaken f,
    h.left.weaken f,h.right.weaken f⟩

theorem liftFin (d : α → ℕ) :
    Seen (Γ.bindFin d) (fun z => A z.1) (fun z => u z.1) (fun z => c z.1) (fun z => w z.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem leftAt (x : ∀ i, C i) (hx : Word Γ (fun i => vector (c i) (x i))) :
    Map Γ u u (fun i => (A i).left (x i)) :=
  h.proj.source.linearMap h.proj.source _ (h.left.apply x hx)

theorem rightAt (x : ∀ i, C i) (hx : Word Γ (fun i => vector (c i) (x i))) :
    Map Γ u u (fun i => (A i).post (x i)) :=
  h.proj.source.linearMap h.proj.source _ (h.right.apply x hx)

theorem ringMaps : Shown Γ (fun i => Augmented.maps (u i) (w i)) :=
  h.proj.source.linear h.inclusion.target

theorem tests : Shown (V := fun i => C i →ₗ[ZMod (p i)] U i →ₗ[ZMod (p i)] W i)
    Γ (fun i => Augmented.system (u i) (c i) (w i)) :=
  h.inclusion.source.linear h.ringMaps

end Seen

end GI.RAM.Auxiliary.SingleExponential.LinearizationRAM
