module

public import Isomorphism.SingleExponential.Auxiliary.Basis.Fiber
public import Isomorphism.SingleExponential.Auxiliary.Basis.Copies
public import GIReduce.Auxiliary.Common.Window

@[expose] public section

/-!
# Subspace motion by units in a displayed subalgebra

The two-copy solver uses the opposite algebra because the motion
is right multiplication. The selected unit is then expressed in
the original ordered subalgebra basis.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

open GI.Auxiliary.Common

namespace Motion

section

variable {p n : ℕ} [Fact p.Prime] {M : Type} [Ring M] [Algebra (ZMod p) M]
    (b : Basis (Fin n) (ZMod p) M) {C : Subalgebra (ZMod p) M}
    (r : Rows C n) (l m : List M)

abbrev a := Window.basis b r

def job : UnitRAM.Job where
  p := p
  V := M
  A := Cᵐᵒᵖ
  m := (a b r).1
  n := n
  a := (a b r).2.map (opLinearEquiv (ZMod p))
  b := b
  ρ := Window.action C
  rs := l
  ts := m

theorem exact : (job b r l m).reply =
    unitCode (a b r).2 (Window.choose b r l m (Double.Base.prime p)) := by
  have eq : ∀ (o : Option Cᵐᵒᵖ) (h : ∀ u ∈ o, IsUnit u),
      Elimination.result (axes ((a b r).2.map (opLinearEquiv (ZMod p)))).tests o =
      unitCode (a b r).2
        (o.pmap (p := IsUnit) (fun u hu => withInverse (a b r).2 u.unop hu.unop) h) := by
    rintro (_|u) _
    · rfl
    exact congrArg (List.cons true) (unop_vector (a b r).2 u)
  exact eq (Window.search b r l m (Double.Base.prime p)) _

end

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {M : α → Type} [∀ i, Ring (M i)] [∀ i, Algebra (ZMod (p i)) (M i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (M i)}
    {C : ∀ i, Subalgebra (ZMod (p i)) (M i)}
    (h : Nonunit.Visible Γ b) (r : ∀ i, Rows (C i) (n i))
    (hr : Word Γ (fun i => matrix (b i) (r i).list))
include h hr

theorem embedding :
    Map Γ (fun i => (a (b i) (r i)).2) b (fun i => (C i).val.toLinearMap) := by
  have e : Shown Γ b := ⟨h.prime,h.size⟩
  exact e.embedded (fun i => (C i).toSubmodule) (fun i => (r i).list)
    (fun i => (r i).span) hr

theorem algebra : Nonunit.Visible Γ (fun i => (a (b i) (r i)).2) :=
  restricted h (fun i => (C i).val) (fun _ => Subtype.val_injective) (embedding h r hr)

variable (l m : ∀ i, List (M i))
    (hl : Word Γ (fun i => matrix (b i) (l i))) (hm : Word Γ (fun i => matrix (b i) (m i)))
include hl hm

theorem input : UnitRAM.Input Γ (fun i => job (b i) (r i) (l i) (m i)) := by
  have hc := opposite (algebra h r hr)
  refine ⟨hc,h.size,hl,hm,?_⟩
  intro β Δ e k he u v hu hv
  have f : Inclusion Γ Δ e := ⟨k,he⟩
  change ∀ i, (C (e i))ᵐᵒᵖ at u
  have t := ((embedding h r hr).weaken f).apply (fun i => (u i).unop)
    (hu.congr fun i => unop_vector (a (b (e i)) (r (e i))).2 (u i))
  exact (h.weaken f).mul v _ hv t

theorem choose : Word Γ (fun i => unitCode (a (b i) (r i)).2
    (Window.choose (b i) (r i) (l i) (m i) (Double.Base.prime (p i)))) :=
  (UnitRAM.serves (input h r hr l m hl hm)).congr fun i => exact (b i) (r i) (l i) (m i)

end Motion

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
