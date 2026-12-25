module

public import Isomorphism.LogSquared.FrameRAM.SweepBills

@[expose] public section

/-! # Pay for the node and its lower panels in one step of the executed sweep -/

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
open Support GI.LogSquared.Positions
namespace Filters

variable {v : Node} {s : List v.v.P.I} {k : ℕ} (g : v.Filters s k)


def cost (v : Node) (c₀ : ℕ) (q : Finset v.v.P.I × ℕ) :=
  (v.v.P.without q.1).reserve q.2 c₀

theorem reserve (hd : s.Nodup) (full : ∀ i, i ∈ s) (large : v.z.M < v.v.active)
    (hk : k = 4*v.z.t) (c₀ : ℕ) :
    price v c₀ + ((children g).map (cost v c₀)).sum ≤ v.v.P.reserve v.v.d c₀ :=
  potential_step (FrameTree.pairBits v.z.r v.z.t Test.familyCap + 3)
    v.v.d c₀ (fun i => 2*v.v.P.w i) v.v.P.u v.z.M Prod.fst Prod.snd (children g)
    (charge g hd hk c₀) (fun j hj => (descent g hd full large j hj).2.1)

structure Accounted (g : v.Filters s k) : Prop where
  visits : ∀ q ∈ children g, q.2 ≤ v.v.d ∧
    (v.v.P.without q.1).rank < v.v.P.rank ∧
      ∑ i ∈ q.1, v.v.P.u i ≤ v.z.M + k*v.z.a
  total : ∀ c₀, price v c₀ + ((children g).map (cost v c₀)).sum ≤ v.v.P.reserve v.v.d c₀

theorem accounted (hd : s.Nodup) (full : ∀ i, i ∈ s) (large : v.z.M < v.v.active)
    (hk : k = 4*v.z.t) : Accounted g := by
  refine ⟨?_,reserve g hd full large hk⟩
  intro q hq
  obtain ⟨hn,hr,hb⟩ := descent g hd full large q hq
  exact ⟨hn,lt_of_eq_of_lt (rest_depth q.1 v.v.P.u v.z.M) hr,hb⟩

end Filters

end Node

end GI.LogSquared.FrameRAM
end
