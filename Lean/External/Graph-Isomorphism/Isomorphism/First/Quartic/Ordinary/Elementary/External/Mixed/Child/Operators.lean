module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Space

@[expose] public section

/-!
# Storing row endomorphisms of each child in canonical order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
include h


variable (T : ∀ i, RowEnd (ZMod (b i).x.B.p) (b i).U)

theorem pack (hw : Word Γ (fun i => (b i).operation (T i))) :
    Word Γ (fun i => (b i).endRow (T i)) := by
  let _ : ∀ i, FiniteDimensional (ZMod (b i).x.B.p) (b i).U :=
    fun i => Module.Finite.of_basis (b i).subBasis
  exact Standard.pack (fun i => (b i).subBasis) h.visible.seen.prime h.k T hw

theorem unpack (hw : Word Γ (fun i => (b i).endRow (T i))) :
    Word Γ (fun i => (b i).operation (T i)) := by
  let _ : ∀ i, FiniteDimensional (ZMod (b i).x.B.p) (b i).U :=
    fun i => Module.Finite.of_basis (b i).subBasis
  exact Standard.unpack (fun i => (b i).subBasis) h.visible.seen.prime h.k T hw

theorem packAt (hw : Word (Γ.bindFin (fun i => (b i).k)) (fun z =>
    (b z.1).x.row ((T z.1).unop ((b z.1).subBasis z.2)).val)) :
    Word Γ (fun i => (b i).endRow (T i)) := by
  let n := fun i => (b i).k
  have f := (h.liftFin n).contract (fun z => (T z.1).unop ((b z.1).subBasis z.2)) hw
  exact h.pack T (Standard.columns (W := fun i => (b i).U) (fun i => (b i).subBasis) h.k
    (fun i => (b i).rows.tests) (fun i => (T i).unop) f)

theorem eval (hw : Word Γ (fun i => (b i).endRow (T i)))
    (v : ∀ i, (b i).U) (hv : Word Γ (fun i => (b i).row (v i))) :
    Word Γ (fun i => (b i).row ((T i).unop (v i))) :=
  Operators.eval (fun i => (b i).rows) (fun i => (b i).rows.tests)
    (fun i => (T i).unop) v h.visible.seen.prime h.width h.width h.basis (h.unpack T hw) hv

theorem atBasis (j : ∀ i, Fin (b i).k) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (b i).row ((b i).subBasis (j i))) :=
  Nonunit.basis_row (fun i => (b i).subBasis) j h.visible.seen.prime h.k hj

theorem expandedBasis : Word (Γ.bindFin fun i => (b i).k) (fun z =>
    (b z.1).x.row ((b z.1).subBasis z.2).val) := by
  let n := fun i => (b i).k
  have p := h.liftFin n
  exact p.expand (fun z => (b z.1).subBasis z.2) (p.atBasis Sigma.snd (Num.finIndex Γ n))

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

