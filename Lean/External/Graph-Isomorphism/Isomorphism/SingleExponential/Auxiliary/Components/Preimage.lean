module

public import Isomorphism.SingleExponential.Auxiliary.Components.Corner
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Displaying linear preimages and testing fullness

The range on the far side is presented by its possibly redundant
columns. Eliminate against those rows and then reduce the resulting
preimage to its canonical basis.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM
open GI.Auxiliary.Common

variable {α : Type} {Γ : Context α} {p n m k : α → ℕ} [∀ i, Fact (p i).Prime]

section

variable {V U W : α → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module (ZMod (p i)) (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (U i)}
    {d : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (W i)}
    {T : ∀ i, V i →ₗ[ZMod (p i)] W i} {S : ∀ i, U i →ₗ[ZMod (p i)] W i}

theorem reduced (h : Shown Γ b) (C : ∀ i, Submodule (ZMod (p i)) (V i))
    (l : ∀ i, List (V i)) (e : ∀ i, rowSpan (ZMod (p i)) (l i) = C i)
    (hl : Word Γ (fun i => matrix (b i) (l i))) :
    BasisRAM.Map Γ (fun i => (standardBasis (b i) (C i)).2) b (fun i => (C i).subtype) := by
  let c := fun i => explicitBasis (b i) (C i) (l i) (e i)
  have eq : c = fun i => standardBasis (b i) (C i) := funext fun i => explicitBasis_eq _ _ _ _
  have t : BasisRAM.Map Γ (fun i => (c i).2) b (fun i => (C i).subtype) :=
    h.embedded C l e hl
  rwa [eq] at t

theorem matching (h : BasisRAM.Map Γ b d T) (r : BasisRAM.Map Γ a d S)
    (C : ∀ i, Submodule (ZMod (p i)) (V i))
    (e : ∀ i, C i = (LinearMap.range (S i)).comap (T i)) :
    BasisRAM.Map Γ (fun i => (standardBasis (b i) (C i)).2) b (fun i => (C i).subtype) := by
  let l := fun i => (axes (a i)).gens.map (S i)
  refine reduced h.source C _ ?_ (h.fiber l r.images)
  intro i
  rw [Fiber.span,e]
  simp only [l,row_span_map,(axes (a i)).spans,Submodule.map_top]

end

theorem topTest {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (C : ∀ i, Subalgebra (ZMod (p i)) (A i))
    (h : BasisRAM.Map Γ (fun i => (standardBasis (b i) (C i).toSubmodule).2) b
      (fun i => (C i).toSubmodule.subtype)) :
    Num Γ (fun i => bit (C i = ⊤)) :=
  (First.Quartic.LabelScheme.bit_eq_num h.source.size h.target.size).congr fun i =>
    congrArg bit (propext (full_rank (b i) (C i)).symm)

end GI.RAM.Auxiliary.SingleExponential.Components
