module

public import GIReduce.Auxiliary.SingleExponential.Components.Common.Meet
public import Isomorphism.SingleExponential.Auxiliary.Components.Endpoints
public import GIMachine.Quartic.Affine.Operators.Flat

@[expose] public section

/-!
# Intersections in common prime coordinates

The local basis at any position can be requested after adjoining a
column number. Each original basis row is reduced against all local
bases, then the rectangular table is flattened in product order.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open GI.Auxiliary.SingleExponential.Components GI.RAM.Quartic

namespace CommonRAM

variable {α : Type} {Γ : Context α} {p m n : α → ℕ} [∀ i, Fact (p i).Prime]
    {C : α → Type} [∀ i, Ring (C i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    {b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}

theorem rows {S : ∀ i, Submodule (ZMod (p i)) (C i)} (h : Subbasis Γ b S) :
    Word Γ (fun i => matrix (b i) (Common.rows (b i) (S i))) :=
  h.images.congr fun _ => columns_eq _ _ _

def Family (Γ : Context α) (b : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i))
    (S : ∀ i, Fin (n i) → Submodule (ZMod (p i)) (C i)) : Prop :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (n (e i)), Num Δ (fun i => (j i).val) →
      Subbasis Δ (fun i => b (e i)) (fun i => S (e i) (j i))

variable {S : ∀ i, Fin (n i) → Submodule (ZMod (p i)) (C i)}
    (t : Shown Γ b) (hn : Num Γ n) (h : Family Γ b S)
include t hn h

theorem constraints (x : ∀ i, C i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Word Γ (fun i => Elimination.row (Common.tests (b i) (S i)) (x i)) := by
  let l := fun i => List.finRange (n i)
  let k := fun i => (l i).length
  have hk : Num Γ k := hn.congr fun _ => (List.length_finRange).symm
  let j := fun z : Σ i, Fin (k i) => (l z.1).get z.2
  have hj : Num (Γ.bindFin k) (fun z => (j z).val) :=
    (Num.finIndex Γ k).congr fun z => by simp [j,l,List.get_eq_getElem]
  have basis := h (Δ := Γ.bindFin k) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩ j hj
  have val := Elimination.reduceRows (Γ := Γ.bindFin k) (p := fun z => p z.1)
    (V := fun z => C z.1)
    (fun z => (axes (b z.1)).tests) (fun z => Common.rows (b z.1) (S z.1 (j z)))
    (fun z => x z.1) (t.prime.liftFin k) (t.width.liftFin k) (rows basis) (hx.liftFin k)
  let f := fun i a (r : C i →ₗ[ZMod (p i)] ZMod (p i)) =>
    r (Common.residual (b i) (S i) a (x i))
  have mat : Word Γ (fun i => Coeff.matrix (l i) (axes (b i)).tests (f i)) :=
    Coeff.write_matrix (xs := l) (cs := fun i => (axes (b i)).tests) (f := f) hk val
  apply (Operators.flatten l (fun i => (axes (b i)).tests) f t.width mat).congr
  intro i
  rw [Elimination.row,Elimination.values,Common.tests,List.map_map]
  rfl

theorem table : Word Γ (fun i => Elimination.rows (Common.tests (b i) (S i))
    (axes (b i)).gens) := by
  let d := fun i => (axes (b i)).gens.length
  let e := fun z : Σ i, Fin (d i) => (axes (b z.1)).gens.get z.2
  have u : Family (Γ.bindFin d) (fun z => b z.1) (fun z => S z.1) := by
    intro β Δ f hf
    exact h (Δ := Δ) (e := fun z => (f z).1) ⟨fun a => hf.1 (some a),fun a i => hf.2 (some a) i⟩
  have raw := constraints (Γ := Γ.bindFin d) (p := fun z => p z.1) (C := fun z => C z.1)
    (b := fun z => b z.1) (S := fun z => S z.1) (t.liftFin d) (hn.liftFin d) u e
    ((t.liftFin d).get (l := fun z => (axes (b z.1)).gens) (t.basis.liftFin d) Sigma.snd (Num.finIndex Γ d))
  let cs := fun i => Common.tests (b i) (S i)
  have ht : Word Γ (fun i => Elimination.rows (cs i) (axes (b i)).gens) := by
    apply (Elimination.map_rows (p := p) (V := C) (cs := cs)
      (l := fun i => (axes (b i)).gens) (fun _ => id) (Elimination.count t.basis) raw).congr
    intro i
    rw [List.map_id]
  exact ht

theorem meet : Subbasis Γ b (fun i => ⨅ j, S i j) := by
  let cs := fun i => Common.tests (b i) (S i)
  have ht := table t hn h
  have hc : Num Γ (fun i => (cs i).length) :=
    (hn.mul t.width).congr fun i => by
      simp only [cs,Common.tests,List.length_map,List.length_product,List.length_finRange]
  exact reduced t _ (fun i => Common.stacked (b i) (S i))
    (fun i => Common.stacked_span (b i) (S i)) (Elimination.kernel_with cs
      (fun i => (axes (b i)).tests) (fun i => (axes (b i)).gens)
      t.prime hc t.width ht t.basis)

end CommonRAM

end GI.RAM.Auxiliary.SingleExponential.Components
