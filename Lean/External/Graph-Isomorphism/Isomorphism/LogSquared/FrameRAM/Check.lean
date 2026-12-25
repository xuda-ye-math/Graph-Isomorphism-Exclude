module

public import Isomorphism.LogSquared.FrameRAM.Data

@[expose] public section

/-! # Test one group element by comparing two cyclic spans in prime coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.Quartic.Elimination
abbrev orbit (b : Node) (x : b.V) := cyclicRows b.B.coeff x

theorem criterion (b : Node) (g : b.H) :
    rowSpan b.Z (ExtensionRows.expand b.B.field (b.orbit (b.operator g b.left))) =
      rowSpan b.Z (ExtensionRows.expand b.B.field (b.orbit b.right)) ↔ g ∈ b.solutions := by
  rw [ExtensionRows.expand_span,ExtensionRows.expand_span,Submodule.restrictScalars_inj]
  exact cyclicRows_iff b.B.coeff _ _

namespace Data
variable (h : Data Γ a)
include h

theorem cyclic (x : ∀ i, (a i).V) (hx : Word Γ (fun i => (a i).put (x i))) :
    Word Γ (fun i => rows (a i).tape.tests ((a i).orbit (x i))) := by
  let l := fun i => List.finRange (a i).B.m
  let n := fun i => (l i).length
  have hn : Num Γ n := h.m.congr fun _ => List.length_finRange.symm
  have hj : Num (Γ.bindFin n) (fun z => ((l z.1).get z.2).val) :=
    (Num.finIndex Γ n).congr fun z => by simp [l]
  have w := h.applyCoeff (e := Sigma.fst) (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩
    (fun z => (l z.1).get z.2) (fun z => x z.1) hj (hx.liftFin n)
  apply (map_rows (p := fun i => (a i).p) (V := fun i => (a i).V)
    (cs := fun i => (a i).tape.tests) (l := l)
    (fun i j => (a i).coefficient j (x i)) hn w).congr
  intro i
  simp only [orbit,cyclicRows,Coordinates.fromBasis,List.map_map]
  rfl

theorem test (g : ∀ i, (a i).H) (hg : Scan.Table Γ (fun i => (a i).act (g i))) :
    Num Γ (fun i => bit (g i ∈ (a i).solutions)) := by
  have hx := h.move (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ g _ hg h.left
  have hs := h.scalar
  have x := hs.expand (h.cyclic (fun i => (a i).operator (g i) (a i).left) hx)
  have y := hs.expand (h.cyclic (fun i => (a i).right) h.right)
  exact (equal_spans (fun i => (a i).tape) _ _ h.field.prime hs.width x y).congr
    fun i => congrArg bit (propext (criterion (a i) (g i)))

end Data

end Node

end GI.LogSquared.FrameRAM
end
