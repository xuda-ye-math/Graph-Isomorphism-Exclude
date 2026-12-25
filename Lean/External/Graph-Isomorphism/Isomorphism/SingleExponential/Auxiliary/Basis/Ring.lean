module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Maps
public import GIMachine.Quartic.Affine.Operators.Constants

@[expose] public section

/-!
# Inversion and restriction of visible multiplication

Solve left multiplication by an ambient unit against the identity
to obtain its inverse. For an opposite algebra only the argument
order in each product changes.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

theorem unop_vector {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    (b : Basis (Fin n) (ZMod p) A) (x : Aᵐᵒᵖ) :
    vector (b.map (opLinearEquiv (ZMod p))) x = vector b x.unop := by
  simp only [vector,axes,Elimination.row,Elimination.values,Coordinates.fromBasis,
    List.map_map,Function.comp_def,Basis.coord_apply]
  rfl

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}

theorem opposite (h : Nonunit.Visible Γ b) :
    Nonunit.Visible Γ (fun i => (b i).map (opLinearEquiv (ZMod (p i)))) := by
  refine ⟨h.prime,h.size,h.one.congr (fun i => (unop_vector (b i) 1).symm),?_⟩
  intro β Δ e f x y hx hy
  exact ((h.weaken f).mul (fun z => (y z).unop) (fun z => (x z).unop)
    (hy.congr fun z => unop_vector (b (e z)) (y z))
    (hx.congr fun z => unop_vector (b (e z)) (x z))).congr
      fun z => (unop_vector (b (e z)) (x z * y z)).symm

theorem inverse (h : Nonunit.Visible Γ b)
    (u : ∀ i, (A i)ˣ) (hu : Word Γ (fun i => vector (b i) (u i).val)) :
    Word Γ (fun i => vector (b i) ((u i)⁻¹).val) := by
  let T := fun i => LinearMap.mulLeft (ZMod (p i)) (u i).val
  have s : Shown Γ b := ⟨h.prime,h.size⟩
  have inj (i) : Function.Injective (T i) := by
    intro x y e
    exact (u i).mul_right_inj.mp e
  have f : Map Γ b b T := by
    refine ⟨s,s,s.collect b (fun i => T i) ?_⟩
    have d := h.liftFin n
    exact d.mul (fun z => (u z.1).val) (fun z => b z.1 z.2) (hu.liftFin n)
      (d.entry Sigma.snd (Num.finIndex Γ n))
  exact f.back inj (fun i => ((u i)⁻¹).val)
    (h.one.congr fun i => congrArg (vector (b i)) (u i).mul_inv.symm)

theorem restricted (h : Nonunit.Visible Γ b)
    {m : α → ℕ} {C : α → Type} [∀ i, Ring (C i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    (f : ∀ i, C i →ₐ[ZMod (p i)] A i) (hi : ∀ i, Function.Injective (f i))
    (ht : Map Γ c b (fun i => (f i).toLinearMap)) : Nonunit.Visible Γ c :=
  h.restrict f c hi ht.source.size ht.images

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
