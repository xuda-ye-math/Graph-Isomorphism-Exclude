module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Price
public import GIReduce.Bound.Ordinary.Enlarge.First
public import GIReduce.Bound.Height.Rows.Classified

@[expose] public section

/-!
# Structural estimates for both tagged requests

The two sides share the same upper group. Every visited label
inherits the parent's top and local order controls. The height
estimate for the first stage uses only the explicit classification
and the outer-height estimates.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Tasks GI.Faithful.Linked

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)

variable (models : GI.CFSG.Factors)

section Both

variable (b : Bool) (h : x.Contains b) {A B : (x.presented b).Side} (q : A.Ticket B)

theorem ticket_controls : q.frame.topLog ≤ F.topLog ∧ q.frame.maxLog ≤ F.maxLog := by
  cases q with
  | first z =>
    obtain ⟨_,ht,hl,_⟩ := x.restore_size b A (z.project (A.left B))
    exact ⟨ht,hl⟩
  | second z =>
    obtain ⟨_,ht,hl,_⟩ := x.restore_size b B (z.project (A.right B))
    exact ⟨ht,hl⟩

include h in
theorem ticket_mass {C : ℕ} (hm : ∀ r, mass (x.P b r) ≤ C * mass (x.core b r h)) :
    q.frame.taskMass ≤ C * F.activeMass b := by
  cases q with
  | first z => exact x.restore_mass b h A (z.project (A.left B)) hm
  | second z => exact x.restore_mass b h B (z.project (A.right B)) hm

include models h in
theorem ticket_classified : q.frame.taskMass ≤ 20480 * F.activeMass b :=
  x.ticket_mass b h q (fun r => x.classified_size models b r h)

include h in
theorem trace_mass {C : ℕ} (hm : ∀ r, mass (x.P b r) ≤ C * mass (x.core b r h))
    (l : List (A.Ticket B)) (hl : l.length ≤ 2) :
    (l.map (fun q => q.frame.taskMass)).sum ≤ 2 * (C * F.activeMass b) :=
  (Query.map_sum_le _ _ _ (fun q _ => x.ticket_mass b h q hm)).trans (Nat.mul_le_mul_right _ hl)

end Both

variable (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (h : x.Contains false)
    {A B : (x.presented false).Side}
    (ha : x.Aligned false A) (hb : x.Aligned false B) (q : A.Ticket B)

include models estimates h ha hb

theorem first_ticket (hp : 0 < q.frame.taskMass) :
    Label.Step q.frame.taskLabel F.taskLabel := by
  have hm := fun r => x.classified_size models false r h
  cases q with
  | first z => exact x.first_step h A ha models estimates hm (z.project (A.left B)) hp
  | second z => exact x.first_step h B hb models estimates hm (z.project (A.right B)) hp

theorem first_exit (hd : 5 ≤ d) :
    (q.frame.taskMass = 0 ∧ q.frame.Reached hd) ∨ (0 < q.frame.taskMass ∧
      q.frame.taskPotential + 1/2^15 ≤ F.taskPotential ∧ q.frame.taskLabel.rank < F.taskLabel.rank) :=
  F.edge _ hd (x.first_ticket models estimates h ha hb q)

end GI.Faithful.Ordinary.Frame.RowSource
