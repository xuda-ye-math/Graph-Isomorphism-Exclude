module

public import Isomorphism.SingleExponential.Auxiliary.Site.Input
public import Isomorphism.SingleExponential.Auxiliary.Basis.Output

@[expose] public section

/-!
# Coefficient images on the normalized comparison

The two given actions may have kernels. Compute each image basis
from the matrices of all its input basis elements. At the identity
a specified transport in the images suffices even in that case.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}

section

variable {p n m : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    [∀ i, Module (A i)ᵐᵒᵖ (V i)] [∀ i, IsScalarTower (ZMod (p i)) (A i)ᵐᵒᵖ (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    (a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (A i))

theorem correction (h : Shown Γ b) (hm : Num Γ m)
    (ha : Word (Γ.bindFin m) (fun z =>
      operation (b z.1) (fun x => op (a z.1 z.2) • x))) :
    Correction Γ b (fun i => (imageBasis (b i) (a i)).2) := by
  let f := fun i => Model.coeff (ZMod (p i)) (A i) (V i)
  have s : Shown Γ a := ⟨h.prime,hm⟩
  have t := (h.liftFin m).pack (fun z => f z.1 (a z.1 z.2)) ha
  have c := s.collect (fun i => rowEndBasis (b i)) (fun i => f i) t
  exact ⟨h,h.endBasis.embedded (fun i => (f i).range.toSubmodule)
    (fun i => Model.imageRows (V := V i) (a i)) (fun i => Model.image_span (a i)) c⟩

end

namespace Visible

variable (h : Visible Γ w)
include h

theorem first :
    Word (Γ.bindFin fun i => (w i).j.m) (fun z =>
      operation (w z.1).j.b (fun x => op ((w z.1).j.firstBasis z.2) • x)) := by
  apply (series_entries (f := fun i => (w i).j.left) h.read.first).congr
  intro z
  rw [Job.firstBasis,Basis.map_apply]
  exact (columns_eq _ _ _).symm

theorem second :
    Word (Γ.bindFin fun i => (w i).j.l) (fun z =>
      operation (w z.1).j.b (fun x => op ((w z.1).j.secondBasis z.2) • x)) := by
  apply (series_entries (f := fun i => (w i).j.right) h.read.second).congr
  intro z
  rw [Job.secondBasis,Basis.map_apply]
  exact (columns_eq _ _ _).symm

theorem left : Correction Γ (fun i => (w i).j.b) (fun i => (w i).leftBasis.2) :=
  correction (fun i => (w i).j.firstBasis) h.space h.read.first_size h.first

theorem right : Correction Γ (fun i => (w i).j.b) (fun i => (w i).rightBasis.2) :=
  correction (fun i => (w i).j.secondBasis) h.space h.read.second_size h.second

theorem identity : Num Γ (fun i => bit ((w i).identityTest = true)) := by
  let d := fun i => Side.fixed (Model.image (w i).F (w i).j.A (w i).j.V)
  have m : Word Γ (fun i => vector (rowEndBasis (w i).j.b) ((d i).action 1).val) :=
    h.space.endRing.one.congr fun i => by rw [map_one]; rfl
  exact pair_present (h.left.specified (A := d) h.right (fun i => (w i).source)
    (fun i => (w i).target) h.source h.target (fun _ => 1) m)

end Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site
