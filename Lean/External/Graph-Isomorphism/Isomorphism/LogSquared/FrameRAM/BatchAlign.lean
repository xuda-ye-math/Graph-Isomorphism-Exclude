module

public import Isomorphism.LogSquared.FrameRAM.BatchUnit

@[expose] public section

/-! # Read the alignment unit of a moved orbit span, with an explicit failure tag -/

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

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

variable (v : Node) (s t : List v.V) (g : v.H)

abbrev adjust := v.v.q.task.primeCorrection v.B.field v.B.coeff v.B.space s t g

theorem adjust_eq :
    (v.adjust s t g).map (fun u => op u.val) =
      (v.alignment (v.v.q.task.movedRows s g) t).run := by
  change _ = v.v.q.task.primeRaw v.B.field v.B.coeff v.B.space s t g
  unfold adjust GI.Position.Batches.Context.primeCorrection
  have eq : ∀ (o : Option v.Cᵐᵒᵖ) (h : ∀ u ∈ o, IsUnit u),
      (o.pmap (p := IsUnit) (fun u hu => withInverse v.B.coeff u.unop hu.unop) h).map
        (fun u => op u.val) = o := by
    rintro (_|u) _ <;> rfl
  exact eq _ _

open Elimination
variable (s t : ∀ i, List (a i).V)
    (hs : Word Γ (fun i => rows (a i).tape.tests (s i)))
    (ht : Word Γ (fun i => rows (a i).tape.tests (t i)))
    (g : ∀ i, (a i).H) (hg : Scan.Table Γ (fun i => (a i).act (g i)))

include hs hg in
theorem Data.moved (h : Data Γ a) :
    Word Γ (fun i => rows (a i).tape.tests ((a i).v.q.task.movedRows (s i) (g i))) := by
  let n := fun i => (s i).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hd := Nonunit.basis_width (fun i => (a i).native) (h.n.mul h.field.size)
  have w := all_rows (xs := s) hd hs
  have x := h.move inc (fun z => g z.1) (fun z => (s z.1).get z.2) (hg.liftFin n) w
  exact map_rows (cs := fun i => (a i).tape.tests) (l := s)
    (fun i => ⇑((a i).operator (g i)).toLinearMap)
    (Elimination.count (cs := fun i => (a i).tape.tests) (xs := s) hs) x

include hs ht hg in
theorem Data.adjustWord (h : Data Γ a) (c : Nonunit.Visible Γ (fun i => (a i).scalarBasis)) :
    Word Γ (fun i => result (Coordinates.fromBasis (a i).reversed).tests
      (((a i).adjust (s i) (t i) (g i)).map (fun u => op u.val))) := by
  apply (UnitRAM.serves (h.alignment c _ t (h.moved s hs g hg) ht)).congr
  intro i
  simp only [adjust_eq]
  rfl

end Node

end GI.LogSquared.FrameRAM
end
