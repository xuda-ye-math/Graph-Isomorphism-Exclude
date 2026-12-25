module

public import Isomorphism.LogSquared.FrameRAM.AlignMatch
public import Isomorphism.LogSquared.FrameRAM.AlignMove

@[expose] public section

/-! # Read the correction returned by the orbit comparison -/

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


namespace Sheet
variable {b : α → Sheet}

structure Read (Γ : Formula.Context α) (b : α → Sheet) : Prop where
  data : Data Γ (fun i => (b i).node)
  coeff : Nonunit.Visible Γ (fun i => (b i).node.scalarBasis)
  gens : PermList Γ (fun i => (b i).s.map (b i).node.act)
  reply : Word Γ (fun i => (b i).node.output (b i).reply.answer)

theorem Read.pull (h : Read Γ b) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Read Δ (b ∘ e) :=
  ⟨h.data.pull inc,h.coeff.weaken inc,Word.weaken h.gens inc,h.reply.weaken inc⟩

theorem Read.unit (h : Read Γ b) (y : ∀ i, (b i).node.V)
    (hy : Word Γ (fun i => (b i).node.put (y i)))
    (g : ∀ i, (b i).node.H) (hg : Scan.Table Γ (fun i => (b i).node.act (g i)))
    (u : ∀ i, (b i).node.Cˣ)
    (eq : ∀ i, (b i).node.adjust ((b i).rows (b i).node.left)
      ((b i).rows (y i)) (g i) = some (u i)) :
    Word Γ (fun i => BasisRAM.vector (b i).node.scalarBasis (u i).val) := by
  have w := h.data.adjustWord _ _
    (h.data.spanRows _ h.gens _ h.data.left)
    (h.data.spanRows _ h.gens _ hy) g hg h.coeff
  apply (w.drop (Num.const Γ 1)).congr
  intro i
  simp only [rows,orbitRows] at eq
  rw [eq,Option.map_some]
  exact BasisRAM.unop_vector (b i).node.scalarBasis (op (u i).val)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
