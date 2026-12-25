module

public import Isomorphism.LogSquared.ReplayRAM.AssemblyAllowance

@[expose] public section

/-! # Every auxiliary packet is one of the displayed top projections -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses WholeJob Site Phase)
namespace Assembly

variable {c : Rules} {w e : ℕ} (S : Assembly c w e)

theorem first {y : Phase} {z : Bits × Bits} (hz : Sum.inl z ∈ requests y) :
    z = projection y := by
  rcases List.mem_cons.mp hz with eq|h
  · exact Sum.inl.inj eq
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp h
    contradiction

theorem fetch {v : Visit} {q r : Bits} (h : S.path.Aux v q r) :
    ∃ (j : Mid c w e v) (z : Row v j), (S.phase v j z).N ≤ S.bound v ∧
      (q,r) = projection (S.phase v j z) := by
  obtain ⟨a,g⟩ := h
  obtain ⟨j,mj,k⟩ := List.mem_flatMap.mp g
  obtain ⟨z,_,mem⟩ := List.mem_flatMap.mp k
  exact ⟨j,z,S.allowed v a j mj z,first (y := S.phase v j z) mem⟩

def tools {k : ℕ} (P : Projector S.proj (k+2)) : S.path.Tools k where
  p := P.code
  size v := 2*S.bound v+2
  time v := LogSquaredBudget (P.a*(w+1+2)^2) P.b (S.bound v) v.d
  sized := ((Paid.const _ _ 2).mul S.bound_paid).add (Paid.const _ _ 2)
  paid := S.bound_paid.change_size _ _
  use v q r h := by
    obtain ⟨j,z,small,he⟩ := S.fetch h
    let y := S.phase v j z
    have a : q = (projection y).1 := congrArg Prod.fst he
    have b : r = (projection y).2 := congrArg Prod.snd he
    rw [a,b]
    constructor
    · have bound : (projection y).1.length+1 ≤ 2*y.N+2 := y.project_size
      change y.N ≤ S.bound v at small
      omega
    intro s hs clean
    exact ((site v j z).project P S.f s hs clean).mono (LogSquaredBudget.mono small le_rfl)

end Assembly

end GI.LogSquared.Replay
end
