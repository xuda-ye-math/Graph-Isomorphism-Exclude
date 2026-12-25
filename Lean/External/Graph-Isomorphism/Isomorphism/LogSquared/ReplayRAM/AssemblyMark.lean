module

public import Isomorphism.LogSquared.ReplayRAM.AssemblyProjection

@[expose] public section

/-! # Encode a tested proposal with its ordinary faithful answer -/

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

def header (a : ℕ) {d : ℕ} (j : Faithful.Input d) : Bits :=
  if j.degree^4 ≤ a^3 then false :: j.payload.encode else true :: false :: j.payload.encode

open GI.RAM.First.Image in
theorem header_word {α : Type} {Γ : Context α} {a d : α → ℕ}
    {j : ∀ i, Faithful.Input (d i)} (ha : Num Γ a)
    (hj : Word Γ (fun i => (j i).payload.encode)) :
    Word Γ (fun i => header (a i) (j i)) := by
  have hd : Num Γ (fun i => (j i).degree) := (readNat hj).1
  have small := (Word.bit Γ false).append hj
  apply (Word.iteLt (Cap.fixed_power ha 3) (Cap.fixed_power hd 4)
    ((Word.bit Γ true).append small) small).congr
  intro i
  unfold header
  split
  · rename_i h
    rw [ite_eq_right (Nat.not_le_of_lt h)]
    rfl
  · rename_i h
    rw [ite_eq_left (Nat.le_of_not_gt h)]
    rfl

def describe (A : Source) (v : Visit) : Command v.d → Bits × Bits
  | .inl z => (true :: true :: z.1,z.2)
  | .inr j => (header v.j.degree j,j.encodeReply (A.fixed.answers v.d v.hd j))

theorem genuine {A : Source} (B : ProgramPath A) (v : Visit) (h : A.Active v) :
    (B.steps v h).map (describe A v) =
      ((B.steps v h).map (command A v)).map Event.code := by
  rw [List.map_map]
  apply List.map_congr_left
  intro z hz
  cases z with
  | inl => rfl
  | inr j =>
    obtain ⟨y,hy,rfl⟩ := B.proposed_mem h j hz
    change (_,_) = ((A.call v y.val).inner :: (A.call v y.val).q,(A.dispatch v y).r)
    rw [A.word v h y hy]
    unfold Source.call header
    split <;> rfl

end GI.LogSquared.Replay
end
