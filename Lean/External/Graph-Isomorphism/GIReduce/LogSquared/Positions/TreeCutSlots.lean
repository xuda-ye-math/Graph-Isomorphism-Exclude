module

public import GIReduce.LogSquared.Positions.TreeCutSupply

@[expose] public section

/-!
# One request family for ordinary leaves and prime affine leaves
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
open scoped GI.LogSquared.Positions.Mixed.Stack
variable {K L : Type} [Group K] [Group L]
variable (F : Type) [Field F] (p : ℕ) [Fact p.Prime] (f : K →* L)

abbrev Slot := Packet F f ⊕ Packet (ZMod p) f

def slotReply : Slot F p f → Type
  | .inl q => Stack.Reply (hit q)
  | .inr q => Stack.Reply (hit q)

variable [Algebra (ZMod p) F]

def slotPrice : Slot F p f → ℕ
  | .inl q => packetSize q p
  | .inr q => packetSize q p

def leftSlot (q : Packet F f) :
    Plan (slotReply F p f) (slotPrice F p f) (hit q) (packetSize q p) :=
  ⟨.ask (.inl q) .done,fun _ => le_rfl⟩

def rightSlot (q : Packet (ZMod p) f) :
    Plan (slotReply F p f) (slotPrice F p f) (hit q) (packetSize q p) :=
  ⟨.ask (.inr q) .done,fun _ => le_rfl⟩

variable [Finite F]

theorem slot_pos (i : Slot F p f) : 0 < slotPrice F p f i := by
  cases i with
  | inl q => exact packet_pos q p
  | inr q => exact packet_pos q p

def slotTask (i : Slot F p f) :
    Passive.Cyclic (ZMod p) K (slotPrice F p f i) (slotReply F p f i) :=
  match i with
  | .inl q => packetJob q p
  | .inr q => packetJob q p

def slotBases {e : ℕ} (b : Basis (Fin e) (ZMod p) F) (i : Slot F p f) :
    Passive.JobBases (slotTask F p f i) := by
  cases i with
  | inl q => exact packetBases q p b
  | inr q => exact packetBases q p (Basis.singleton (Fin 1) (ZMod p))

theorem slot_scalar (i : Slot F p f) :
    Passive.scalarFibre (slotTask F p f i).task (f.comp (slotTask F p f i).incl).rangeRestrict := by
  cases i with
  | inl q => exact packet_scalar q p
  | inr q => exact packet_scalar q p

end Cut

end Mixed
end GI.LogSquared.Positions
end

