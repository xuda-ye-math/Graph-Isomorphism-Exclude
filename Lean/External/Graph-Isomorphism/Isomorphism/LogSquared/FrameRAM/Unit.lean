module

public import Isomorphism.LogSquared.FrameRAM.Algebra

@[expose] public section

/-! # Correct the chosen representative after compressing the coset -/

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

open GI.RAM.Auxiliary.SingleExponential
attribute [local instance] coeffAlg coeffTower oppTower

variable (v : Node)

abbrev seek (g : v.H) :=
  GI.FiniteAlgebra.cyclicUnit (Double.Base.prime v.p) v.scalarBasis v.tape
    (v.operator g v.left) v.right

def certify (r : Stack.Reply v.solutions) : v.v.Certificate where
  result := r
  unit := (r.answer.bind fun c => v.seek c.rep).getD 1
  correct := by
    intro c hc
    have hv : c.rep ∈ v.solutions := by
      rw [← r.sound,hc]
      exact mem_rightSet_self _ _
    have he := cyclicUnit_correct (Double.Base.prime v.p) v.scalarBasis v.tape
      (v.operator c.rep v.left) v.right
    rw [hc,Option.bind_some]
    unfold seek
    split at he
    · exact False.elim (he hv)
    · next u eq => rw [eq]; exact he

variable (h : Data Γ a) (c : Nonunit.Visible Γ (fun i => (a i).scalarBasis))
include h c

theorem Data.seekWord (g : ∀ i, (a i).H)
    (hg : Scan.Table Γ (fun i => (a i).act (g i))) :
    Word Γ (fun i => BasisRAM.unitCode (a i).scalarBasis ((a i).seek (g i))) := by
  have x := h.move (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ g _ hg h.left
  exact BasisRAM.cyclicUnit c (fun i => (a i).tape)
    (fun i => (a i).operator (g i) (a i).left) (fun i => (a i).right) x h.right
    (h.primeOrbit _ x) (h.primeOrbit _ h.right)

end Node

end GI.LogSquared.FrameRAM
end
