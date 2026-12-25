module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.RuleAnchor
public import Isomorphism.SingleExponential.Auxiliary.Operators.Send

@[expose] public section

/-!
# Sending the ordered unital rule to the two-correction solver
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows.RuleJob

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM MulOpposite
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches GI.Auxiliary.Projection
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open Double
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

section Build

variable {α : Type} {Γ : Formula.Context α}
    {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {K G X C V : α → Type} [∀ i, Field (K i)] [∀ i, Group (G i)]
    [∀ i, DecidableEq (G i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (C i)] [∀ i, Algebra (K i) (C i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    (P : ∀ i, Anchor (Coefficients.constant (K := K i) (G := G i) (C := C i)) (V i))
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i))
    (c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i))
    (letters : ∀ i, Tables.Subset.Domain (X i))
    (π : ∀ i, G i →* Equiv.Perm (X i)) (inj : ∀ i, Function.Injective (π i))
    (l : ∀ i, List (G i)) (top : ∀ i, listGroup (l i) = ⊤)
    (x y : ∀ i, V i) (pos : ∀ i, 0 < n i)

local notation "z" => (fun i => build (P i) (b i) (c i) (letters i) (π i) (inj i)
  (l i) (top i) (x i) (y i) (pos i))

theorem buildRead (h : AnchorRAM.Presented Γ P b c (fun i => (z i).u) l)
    (hx : Word Γ (fun i => vector (b i) (x i))) (hy : Word Γ (fun i => vector (b i) (y i))) :
    Double.Read Γ z := by
  have first := h.display.right
  have second := h.display.flip.right
  have base := h.display.read.source
  have labels := AnchorRAM.compressed z h.degree h.labels
  refine ⟨base.prime,Num.const _ 1,?_,?_,?_,?_,?_,?_,?_,labels,?_⟩
  · exact (Word.const _ (Codec.nat.list.list.list.put [[[1]]])).congr
      fun i => (Base.prime_table (p := p i)).symm
  · exact hx.congr fun i => (singleton_vector (b i) (x i)).symm
  · exact hy.congr fun i => (singleton_vector (b i) (y i)).symm
  · exact sub_table (C := fun i => (actionOver (ZMod (p i)) (P i).post).range) base first.coeff
  · exact sub_data (C := fun i => (actionOver (ZMod (p i)) (P i).post).range) base first.coeff
  · exact sub_table (C := fun i => (actionOver (ZMod (p i)) (P i).pre).range) base second.coeff
  · exact sub_data (C := fun i => (actionOver (ZMod (p i)) (P i).pre).range) base second.coeff
  let t : ∀ i, List (G i) := fun i => (z i).listed
  let f := fun i => ⇑(z i).u
  let r := fun i => (t i).length
  have hr := Atom.Probe.count (l := t) (f := f) labels
  have he := Atom.Probe.entries (l := t) (f := f) labels h.degree
  let g := fun a : Σ i, Fin (r i) => (t a.1).get a.2
  have row := (h.liftFin r).atLabel g he
  apply series_word (f := fun i j => (z i).lift ((t i).get j)) hr
  exact ((base.liftFin r).unpack _ row).congr fun e =>
    (Base.matrix (b e.1) ((P e.1).ρ.act (g e))).symm

end Build

theorem Visible.read {α : Type} {Γ : Formula.Context α} {j : α → RuleJob} (h : Visible Γ j) :
    Double.Read Γ (fun i => (j i).job) :=
  buildRead (fun i => (j i).anchor) (fun i => (j i).v) (fun i => (j i).c)
    (fun i => (j i).letters) (fun i => (j i).π) (fun i => (j i).inj)
    (fun i => (j i).l) (fun i => (j i).top) (fun i => (j i).P.left) (fun i => (j i).P.right)
    (fun i => (j i).pos) h.presented h.source h.target

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows.RuleJob
