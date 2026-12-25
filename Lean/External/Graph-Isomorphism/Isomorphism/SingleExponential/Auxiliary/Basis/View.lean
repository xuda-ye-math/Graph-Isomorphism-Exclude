module

public import Isomorphism.SingleExponential.Auxiliary.Double.Units

@[expose] public section

/-!
# Ordered prime-field bases and their linear operators

A basis fixes a coordinate order independently of any surrounding
space. A row endomorphism can be stored as a list of images or as
a single vector in the ambient matrix algebra.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open First.Quartic.Inflation.Affine.Mixed

section

variable {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (b : Basis (Fin n) (ZMod p) V)

abbrev axes := Coordinates.fromBasis b
abbrev vector (x : V) := Elimination.row (axes b).tests x
abbrev matrix (l : List V) := Elimination.rows (axes b).tests l
abbrev operation (T : V → V) := matrix b ((axes b).gens.map T)

variable {m : ℕ} {W : Type} [AddCommGroup W] [Module (ZMod p) W]
    (c : Basis (Fin m) (ZMod p) W)

abbrev columns (T : V → W) := matrix c ((axes b).gens.map T)

theorem columns_eq (T : V → W) :
    columns b c T = matrix c ((List.finRange n).map fun j => T (b j)) := by
  simp only [columns,axes,Coordinates.fromBasis,List.map_map,Function.comp_def]

end

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]

structure Shown (Γ : Formula.Context α)
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)) : Prop where
  prime : Num Γ p
  size : Num Γ n

namespace Shown

variable {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)} (h : Shown Γ b)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) : Shown Δ (fun z => b (e z)) :=
  ⟨h.prime.weaken f,h.size.weaken f⟩

theorem reindex (e : β → α) : Shown (Γ.reindex e) (fun z => b (e z)) :=
  ⟨h.prime.reindex e,h.size.reindex e⟩

theorem liftFin (m : α → ℕ) : Shown (Γ.bindFin m) (fun z => b z.1) :=
  ⟨h.prime.liftFin m,h.size.liftFin m⟩

theorem width : Num Γ (fun i => (axes (b i)).tests.length) :=
  Nonunit.basis_width b h.size

theorem basis : Word Γ (fun i => matrix (b i) (axes (b i)).gens) :=
  Nonunit.basis_rows b h.prime h.size

theorem entry (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector (b i) (b i (j i))) :=
  Nonunit.basis_row b j h.prime h.size hj

theorem get {l : ∀ i, List (V i)} (hl : Word Γ (fun i => matrix (b i) (l i)))
    (j : ∀ i, Fin (l i).length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector (b i) ((l i).get (j i))) :=
  Elimination.row_at h.width hl hj

theorem endBasis : Shown Γ (fun i => rowEndBasis (b i)) :=
  ⟨h.prime,h.size.mul h.size⟩

theorem endRing : Nonunit.Visible Γ (fun i => rowEndBasis (b i)) :=
  Nonunit.of_table (fun i => rowEndBasis (b i)) h.prime (h.size.mul h.size)
    (Double.Padded.constants b h.prime h.size)

theorem pack (T : ∀ i, RowEnd (ZMod (p i)) (V i))
    (ht : Word Γ (fun i => operation (b i) (T i).unop)) :
    Word Γ (fun i => vector (rowEndBasis (b i)) (T i)) := by
  let _ : ∀ i, FiniteDimensional (ZMod (p i)) (V i) := fun i => Module.Finite.of_basis (b i)
  exact Standard.pack b h.prime h.size T ht

theorem unpack (T : ∀ i, RowEnd (ZMod (p i)) (V i))
    (ht : Word Γ (fun i => vector (rowEndBasis (b i)) (T i))) :
    Word Γ (fun i => operation (b i) (T i).unop) := by
  let _ : ∀ i, FiniteDimensional (ZMod (p i)) (V i) := fun i => Module.Finite.of_basis (b i)
  exact Standard.unpack b h.prime h.size T ht

theorem eval (T : ∀ i, RowEnd (ZMod (p i)) (V i))
    (ht : Word Γ (fun i => vector (rowEndBasis (b i)) (T i)))
    (x : ∀ i, V i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Word Γ (fun i => vector (b i) ((T i).unop (x i))) :=
  Operators.eval (fun i => axes (b i)) (fun i => (axes (b i)).tests)
    (fun i => (T i).unop) x h.prime h.width h.width h.basis (h.unpack T ht) hx

end Shown

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
