module

public import Isomorphism.LogSquared.CarrierRAM.Limits
public import Isomorphism.LogSquared.GuardRAM.Admissible
public import Isomorphism.LogSquared.LinearRAM.Envelope

@[expose] public section

/-! # Encoding recursive vector and attachment data at the new scale -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry.Carrier
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open Track
variable {d e : ℕ} {j : Internal d} {R : Frame j}

open GI.Quartic.Large.Linear GI.Quartic.OrdinaryRAM
open Jobs.Visible.Limits
open GI.RAM GI.RAM.Formula


abbrev pairQuery (z : Child R e) :=
  GI.LogSquared.CoreRAM.query j z.problem z.pair.source z.pair.target

abbrev attachmentQuery (a : FullAttachment R e) : Jobs.Join.Query :=
  ⟨d,j,R,shape e,e,attach a⟩

theorem child_bound (main : GI.CFSG) (z : Child R e) :
    Jobs.Transport.Fits (pairQuery z) ((Cost.extent j e)^vectorPower) :=
  fits_at main z.problem z.bounded z.roots z.reached z.pair.source z.pair.target

theorem child_within (main : GI.CFSG) (z : Child R e) (r : z.frame.Raw) (ok : z.pair.Good r) :
    Within (Cost.extent j e) (Jobs.childPacket (child z)) r := by
  have b := child_bound main z
  exact ⟨b.length.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    Jobs.Visible.Limits.child_size (v := chartPower) _ b _ ok.2⟩

theorem attach_within (main : GI.CFSG) (a : FullAttachment R e) (r : a.parent.frame.Raw)
    (ok : a.parent.pair.Good r) :
    Within (Cost.extent j e) (Jobs.attachmentPacket (attach a)) r := by
  have b := child_bound main a.parent
  exact ⟨(Jobs.Join.Query.size (q := attachmentQuery a) b).trans (Nat.le_add_left _ _),
    Jobs.Visible.Limits.child_size (v := chartPower) _ b _ ok.2⟩

def vectorsWire (R : Frame j) (e : ℕ) : AuxWire (vectors R e) :=
  ⟨fun z => (Jobs.childPacket (child z)).input,fun z => (Jobs.childPacket (child z)).output⟩

def attachWire (R : Frame j) (e : ℕ) : AuxWire (fullAttachments R e) :=
  ⟨fun a => (Jobs.attachmentPacket (attach a)).input,
    fun a => (Jobs.attachmentPacket (attach a)).output⟩

def wire (R : Frame j) (e : ℕ) : AuxWire (extra R e) :=
  Wire.LinearPlay.join (vectorsWire R e) (attachWire R e)

end GI.LogSquared.Wide.VectorEntry.Carrier
end
