module

public import Isomorphism.LogSquared.AffineRAM.Request

@[expose] public section

/-! # Composition laws for charged call transcripts -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem Positive Leaf)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
    {K : GI.LogSquared.Cyclic.Block}

open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open GI.RAM.Quartic
open GI.LogSquared.Affine (Rows)
open GI.LogSquaredBudget (domain domain_le product sum power)
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

namespace Budget
variable {a b d N l m e f : ℕ} {s t : Script}

theorem empty : Budget K l a b d N [] := ⟨Nat.zero_le _,by intro _ h; contradiction⟩

theorem lift (h : Budget K l a b d N s) (hl : l ≤ m) (ha : a ≤ e) (hb : b ≤ f) :
    Budget K m e f d N s := by
  refine ⟨h.count.trans (Chief.raise ha hb),?_⟩
  intro x hx
  obtain ⟨v,hv,rfl⟩ := h.events x hx
  exact ⟨v,hv.trans (Nat.pow_le_pow_right
    ((by decide : 0 < 2).trans_le (LogSquaredBudget.domain_two _ _)) (Nat.succ_le_succ hl)),rfl⟩

theorem append (h : Budget K l a b d N s) (g : Budget K m e f d N t) :
    Budget K (max l m) (a+e) (b+f+1) d N (s ++ t) := by
  constructor
  · rw [List.length_append]
    exact sum h.count g.count
  intro x hx
  rcases List.mem_append.mp hx with z | z
  · exact (h.lift (le_max_left _ m) le_rfl le_rfl).events x z
  exact (g.lift (le_max_right l _) le_rfl le_rfl).events x z

theorem many {I : Type} (xs : List I) (g : I → Script)
    (n : xs.length ≤ LogSquaredBudget e f N d) (h : ∀ i ∈ xs, Budget K l a b d N (g i)) :
    Budget K l (e+a) (f+b) d N (xs.flatMap g) := by
  constructor
  · exact (GI.Query.flatMap_length_le xs g _ (fun i hi => (h i hi).count)).trans
      (product n (le_refl _))
  intro x hx
  obtain ⟨i,hi,ht⟩ := List.mem_flatMap.mp hx
  exact (h i hi).events x ht

theorem charge (v : WindowCall.Request) (h : v.width ≤ GI.LogSquared.Listed.limit d N l) :
    Budget K l 0 0 d N [v.event K] := by
  constructor
  · simp [LogSquaredBudget]
  intro x hx
  exact ⟨v,h,(List.mem_singleton.mp hx).symm⟩

end Budget

end GI.LogSquared.ProjectionRAM.ModuleStep
end
