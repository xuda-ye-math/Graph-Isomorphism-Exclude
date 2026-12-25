module

public import Isomorphism.LogSquared.FrameRAM.PairGrid
public import GIReduce.LogSquared.Positions.TreePassiveWeight

@[expose] public section

/-! # Debit all children of the stored matrix to the removed batch -/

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
open GI.LogSquared.Positions GI.Service
namespace Sheet

variable {b : Sheet} {l : List b.node.v.P.I} {D : b.node.Book l}
    {w : b.Hit} {x : b.Mark} {t : b.group}

namespace Grid
variable (g : Grid D w)

theorem billed : ∀ q ∈ g.bills, Billed (fun _ : ℕ => b.B) id b.node.v.d b.node.v.P.w q := by
  intro q hq
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hq
  have h := (g.run v.1 v.2).price
  refine ⟨?_,fun n hn => ⟨h.2 n hn,rfl⟩⟩
  rw [List.map_id]
  exact h.1

def children := g.bills.flatMap Prod.snd

theorem bounded : ∀ n ∈ g.children, n ≤ b.node.v.d := by
  intro n hn
  obtain ⟨q,hq,hn⟩ := List.mem_flatMap.mp hn
  exact ((g.billed q hq).2 n hn).1

theorem childMass (c₀ : ℕ) (c : b.node.v.P.I → ℕ)
    (hw : ∀ i, 2*b.node.v.P.w i ≤ c i) :
    (g.children.map fun n => mass n c₀ c (Finset.univ \ b.B)).sum ≤
      g.bills.length * (5 * mass b.node.v.d c₀ c Finset.univ) :=
  pay_list (fun _ : ℕ => b.B) id b.node.v.d c₀ c b.node.v.P.w hw g.bills g.billed

end Grid

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
