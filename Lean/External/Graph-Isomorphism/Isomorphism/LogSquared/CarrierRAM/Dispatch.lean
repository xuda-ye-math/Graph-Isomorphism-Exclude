module

public import Isomorphism.LogSquared.CarrierRAM.Recursive
public import Isomorphism.LogSquared.CarrierRAM.Width

@[expose] public section

/-! # Tagged payloads in the four network branches -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.Carrier
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track
variable {d e : ℕ} {j : Internal d} {R : Frame j}

open GI.Quartic.Large.Linear GI.Quartic.OrdinaryRAM
open Jobs.Visible.Limits
open GI.RAM GI.RAM.Formula

open GI.Faithful.Ordinary.Elementary GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open scoped IsMulCommutative GI.Faithful.Layer.Slice
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype
variable {hd : 5 ≤ d}

abbrev jobs (R : Frame j) (e : ℕ) (hd : 5 ≤ d) := Stages.jobs R e hd (extra R e)
abbrev envelope (R : Frame j) (e : ℕ) (hd : 5 ≤ d) :=
  Wire.LinearPlay.envelope R e hd (MarkedChart.wire R e hd) (wire R e)

def atJob : ∀ z : (jobs R e hd).Job, Jobs.Packet ((jobs R e hd).Reply z)
  | .inl v => MarkedChart.packet v
  | .inr (.inl v) => Wire.LinearPlay.packet v
  | .inr (.inr (.inl v)) => Jobs.childPacket (child v)
  | .inr (.inr (.inr v)) => Jobs.attachmentPacket (attach v)

theorem principal_input {α : Type} (p : Jobs.Packet α) :
    p.input.length ≤ p.word.length + 2 := by
  rcases p with ⟨k,w,f,i⟩
  cases k <;> simp only [Jobs.Packet.input,Jobs.tag,List.length_cons] <;> omega

theorem input_bound (z : (jobs R e hd).Job) :
    ((envelope R e hd).input z).length ≤ (atJob z).word.length + 5 := by
  refine Nat.le_trans ?_
    (Nat.add_le_add_right (principal_input (atJob z)) 3)
  rcases z with v | v | v | v
  · exact Nat.add_le_add_left (by decide : 1 ≤ 3) _
  · exact Nat.add_le_add_left (by decide : 2 ≤ 3) _
  · exact le_rfl
  · exact le_rfl

theorem output_eq (z : (jobs R e hd).Job) :
    (envelope R e hd).output z = (atJob z).output := by
  rcases z with v | v | v | v <;> rfl

end GI.LogSquared.Wide.VectorEntry.Carrier
end
