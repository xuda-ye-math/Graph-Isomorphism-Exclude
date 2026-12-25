module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Blocks
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Algebra

@[expose] public section

/-!
# Scalar and passive equations

Read the scalar basis as prime-field endomorphisms of the original
space. Then read the two adjacent levels of the chief series for
each passive slot. No route data is needed for either block.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Independent

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    {w : ∀ i, Route (z i).C.activePerm}

namespace Shown

variable (h : Shown Γ z)
include h

theorem scalarRows : Word Γ (fun i =>
    Elimination.rows (z i).M.coords.endomorphisms.tests (z i).scalarRows) := by
  exact Operators.fromBasisRows (p := fun i => (z i).p)
    (V := fun i => Module.End (ZMod (z i).p) (z i).M.V)
    (n := fun i => (z i).M.coords.endomorphisms.dimension)
    (fun i => (z i).M.coords.endomorphisms) (fun i => (z i).M.coords.endomorphisms.elimBasis)
    h.data.prime h.data.endWidth h.data.endDimension h.data.endBasis
    (fun i => (z i).scalarRows) h.data.commutantImages

theorem passiveRows : Word Γ (fun i =>
    Elimination.rows (z i).M.coords.endomorphisms.tests (z i).passiveRows) := by
  let l := fun i => (z i).C.lineSlots
  let n := fun i => (l i).length
  let j := fun a : Σ i, Fin (n i) => ((l a.1).get a.2).val
  have k := h.layers.liftFin n
  have idx : Num (Γ.bindFin n) (fun a => (j a).val) :=
    k.lineAt (j := Sigma.snd) (Num.finIndex Γ n)
  have rows := k.data.slotRows k.view (fun a => (z a.1).C) j
    (k.survey.level (fun a => (j a).castSucc) idx)
    (k.survey.level (fun a => (j a).succ) (idx.add (Num.const _ 1)))
  exact collectRows (cs := fun i => (z i).M.coords.endomorphisms.tests)
    l (fun i a => (z i).C.slotRows a.val) h.layers.lineLength rows

theorem fixedRows : Word Γ (fun i =>
    Elimination.rows (z i).M.coords.endomorphisms.tests (z i).fixedRows) :=
  Elimination.append_rows h.scalarRows h.passiveRows

end Shown

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
