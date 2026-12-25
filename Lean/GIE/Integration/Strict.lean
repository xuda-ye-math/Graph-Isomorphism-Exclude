module

public import GIE.Integration.Descent
public import GIE.Labels.Complete
public import GIE.Factors.Plan

@[expose] public section

/-! # The list and graph algorithms with only the abelian marking problem left -/

noncomputable section
namespace GIE

open GI GI.FiniteAlgebra.Transport GI.LogSquared.Feedback GI.RAM.First.Quartic.Inflation
open GIE.Machine

open Labels Descent

def listScale (a b : ℕ) := 2 ^ (a * (Nat.clog 2 (b+2))^2)

theorem boundary_of_provider (classification : GI.CFSG) (p : Provider) :
    ∃ a, BoundarySolver (listScale a) := by
  obtain ⟨L,v⟩ := port_of_provider classification p
  obtain ⟨r,a,c,h⟩ := standalone (k := 0) (N := fun q : Instance => q.input.length)
    (d := fun q => L.price q.b) (x := Instance.input)
    (y := fun q => (Codec.fullReply q.b).put (L.full q)) L.run_full (fun _ => le_rfl)
  refine ⟨a*3^2,r,c,fun q => ⟨L.full q,L.full_correct q,(h q).mono ?_⟩⟩
  rw [v]
  exact Nat.mul_le_mul_right _
    (Threshold.squared_factor _ _ _ _ (Threshold.clog_power q.b 3 _ (Hypergraph.cube q.b)))

theorem strict_of_abelian (classification : GI.CFSG) (ab : Gap.Plan Gap.comm) :
    Nonempty Provider := Gap.provider ab (Gap.nonabelian_plan classification)

end GIE
