module

public import Isomorphism.LogSquared.ReplayRAM.Program

@[expose] public section

/-! # Charge a rejected proposal only on its actual path -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace ProgramPath

variable {A : Source} {k : ℕ} {B : ProgramPath A}

theorem proposed_mem {v : Visit} (h : A.Active v) (j : Faithful.Input v.d)
    (hj : Sum.inr j ∈ B.steps v h) :
    ∃ y ∈ A.offers v h, y.val = j := by
  apply List.mem_map.mp
  rw [← B.trace]
  exact List.mem_filterMap.mpr ⟨_,hj,rfl⟩

def Aux (B : ProgramPath A) (v : Visit) (q r : Bits) : Prop :=
  ∃ h : A.Active v, Sum.inl (q,r) ∈ B.steps v h

theorem origin (v : Visit) {q r : Bits} (hz : (⟨true,q,r⟩ : Event) ∈ B.path v) :
    (∃ u, q = true :: u ∧ B.Aux v u r) ∨
    (∃ j : Faithful.Input v.d, j.degree ≤ A.radius v.d ∧ q = false :: j.payload.encode ∧
      r = j.encodeReply (A.base.answer j)) := by
  rw [path] at hz
  split at hz
  · rename_i h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hz
    cases j with
    | inl z =>
      rcases z with ⟨u,w⟩
      cases he
      exact .inl ⟨_,rfl,h,hj⟩
    | inr j =>
      obtain ⟨y,hy,rfl⟩ := proposed_mem h j hj
      rw [command,Source.call] at he
      split at he
      · cases he
      · rename_i no
        cases he
        exact .inr ⟨_,A.short v h y hy no,rfl,rfl⟩
  · rename_i h
    rw [List.mem_singleton] at hz
    cases hz
    exact .inr ⟨v.j,Nat.le_of_not_gt h,rfl,rfl⟩

structure Tools (B : ProgramPath A) (k : ℕ) where
  p : Program
  size : Visit → ℕ
  time : Visit → ℕ
  sized : Paid Visit.size Visit.d size
  paid : Paid Visit.size Visit.d time
  use (v : Visit) (u r : Bits) : B.Aux v u r →
    u.length ≤ size v ∧ Charge p (k+2) (header v.d u) r (time v)

end ProgramPath

end GI.LogSquared.Replay
end
