module

public import GIE.Descent.Combine
public import GIE.Integration.Structure
public import GIE.Hypergraph.Price

@[expose] public section

/-! # Reduction to strict certificates, with no row count in the parameter -/

noncomputable section
namespace GIE

open GI GI.FiniteAlgebra.Transport GI.LogSquared.Feedback GI.RAM.First.Quartic.Inflation
open GIE.Machine

open GIE.Labels

def ListBound (p : RAM.Program) (a c : ℕ) : Prop :=
  ∀ q : Instance, ∃ z : Candidate.Result q.b,
    answers z = {g | Labels.Matches q.left q.right g} ∧
    (∀ r, z = some r → r.generators.length ≤ q.b*q.b) ∧
    RAM.RunsIn p q.input (Candidate.record z) (LogSquaredBudget a c q.input.length q.b)

theorem port_of_provider (classification : GI.CFSG) (p : Descent.Provider) :
    ∃ L : Port, L.price = max 5 := by
  obtain ⟨S,h⟩ := subsets_service classification
  obtain ⟨⟨T⟩,_⟩ := backends classification
  exact ⟨Descent.port p S T h,rfl⟩

theorem list_of_provider (classification : GI.CFSG) (p : Descent.Provider) :
    ∃ (r : RAM.Program) (a c : ℕ), ListBound r a c := by
  obtain ⟨L,v⟩ := port_of_provider classification p
  obtain ⟨r,a,c,h⟩ := standalone (k := 0) (N := fun q : Instance => q.input.length)
    (d := fun q => L.price q.b) (x := Instance.input)
    (y := fun q => Candidate.record (L.answer q)) L.run (fun _ => le_rfl)
  refine ⟨r,a*3^2,c,fun q => ⟨_,L.exact q,L.short q,(h q).mono ?_⟩⟩
  rw [v]
  exact Nat.mul_le_mul_right _
    (Threshold.squared_factor _ _ _ _ (Threshold.clog_power q.b 3 _ (Hypergraph.cube q.b)))

theorem adaptive_of_provider (classification : GI.CFSG) (p : Descent.Provider) :
    ∃ (r : RAM.Program) (a c : ℕ), Adaptive r a c (fun b => (Nat.clog 2 (b+2))^2) := by
  obtain ⟨L,v⟩ := port_of_provider classification p
  obtain ⟨r,a,c,h⟩ := adaptive_of_cfsg classification L
  refine ⟨r,a*5^2,c,h.change ?_⟩
  intro b _
  rw [factor,v,Trees.degree]
  have j : max (b^5) (max 5 b) + 2 ≤ (b+2)^5 := by
    have j := Threshold.fifth_parameter b b 1 (by simp)
    have k := (Hypergraph.cube b).trans (Nat.pow_le_pow_right (by omega : 0 < b+2)
      (by decide : 3 ≤ 5))
    rw [Nat.one_mul] at j
    omega
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (Threshold.clog_power b 5 _ j) 2

theorem exclusion_of_provider (classification : GI.CFSG) (p : Descent.Provider)
    {b : ℕ → ℕ} {C : ℕ} (poly : ∀ h, 3 ≤ h → 2 ≤ b h ∧ b h+2 ≤ (h+2)^C)
    (boundary : BoundaryEstimate b) (seed : SeedEstimate b) : UniformExclusion :=
  sharp_exclusion (adaptive_of_provider classification p) poly boundary seed

end GIE
