module

public import Isomorphism.LogSquared.FrameRAM.AlignMove

@[expose] public section

/-! # Use one choice of units on the full stabilizer, trivial on the corrected kernel -/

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

structure Sheet where
  node : Node
  B : Finset node.v.P.I
  s : List node.H
  correct : listGroup s = node.cutGroup B
  reply : Stack.Reply (node.alignSet (node.cutGroup B))

namespace Sheet

variable (b : Sheet)
abbrev K := b.node.cutGroup b.B
abbrev R := b.node.v.q.task
abbrev U := b.R.orbitSpan b.K b.node.left
abbrev group := Batch.sourceGroup b.R b.K b.node.left
abbrev rows := b.node.orbitRows b.s

theorem carries (y : b.node.V) (g : b.node.H)
    (h : b.R.aligns b.U (b.R.orbitSpan b.K y) g) :
    let w := b.node.adjust (b.rows b.node.left) (b.rows y) g
    w = some (w.getD 1) ∧
      b.U.map (b.R.move g (w.getD 1)).toLinearMap = b.R.orbitSpan b.K y := by
  let s := b.rows b.node.left
  let t := b.rows y
  have e : rowSpan b.node.F s = b.U :=
    (b.R.spanRows_correct _ _ _ b.correct).2.2
  have f : rowSpan b.node.F t = b.R.orbitSpan b.K y :=
    (b.R.spanRows_correct _ _ _ b.correct).2.2
  rw [← e,← f,← b.R.primeCorrection_iff b.node.B.field b.node.B.coeff b.node.B.space] at h
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp h
  have z := b.R.primeCorrection_some b.node.B.field b.node.B.coeff b.node.B.space s t g hu
  rw [e,f] at z
  dsimp only
  rw [show b.node.adjust (b.rows b.node.left) (b.rows y) g = some u from hu]
  exact ⟨rfl,z⟩

def lifts : b.R.Corrections ⊤ b.U where
  coeff g := if g.val ∈ b.K then 1 else
    (b.node.adjust (b.rows b.node.left) (b.rows b.node.left) g.val).getD 1
  identity := ite_eq_left (Subgroup.one_mem _)
  carries g := by
    split
    · next h => rw [b.R.move_basic,b.R.orbitSpan_preserved _ _ _ h]
    exact (b.carries b.node.left g.val g.property.2).2

theorem fixed (g : b.group) (h : g.val ∈ b.K) : b.lifts.coeff g = 1 :=
  ite_eq_left h

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
