module

public import Isomorphism.LogSquared.LocalRAM.Initial
public import Isomorphism.First.Quartic.Ordinary.Exit.Top

@[expose] public section

/-!
# Uniform storage for ordinary addresses

The exponent of the ticket bound is fixed before the input.
Both the packet header and the full answer in the cover fit in
the same space, even at a child with an empty top.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

open GI.Bound GI.Faithful.Ordinary
variable {c : Rules} {w e k : ℕ}

open GI.LogSquared.CoreRAM

namespace Job

variable {p r : ℕ} {P : Projections c w} {f : Responses}
    {y : α → Job}


open GI.Quartic.OrdinaryRAM (visiblePacket initialVisible AuxWire Reach)
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame
universe i

variable {u l : ℕ} {x : Job}
abbrev OrdinaryAt (x : Job) (l : ℕ) := Track.Ticket x.F l

def message (z : x.OrdinaryAt l) :=
  false :: (Codec.nat.put x.j.measure ++ visiblePacket z.frame)

def capacity (x : Job) (l : ℕ) :=
  (Mixed.packet l).eval (x.d+2) x.j.measure

def workspace (x : Job) (l : ℕ) :=
  x.j.measure + 2 + (x.capacity l)^8 + (x.capacity l + 2)^5

theorem Reads.capacity_num (hy : Reads Γ y) (l : ℕ) :
    Num Γ (fun t => (y t).capacity l) :=
  (Cap.fixed_power (hy.degree.add (Num.const Γ 2)) (Mixed.packet l).param).mul
    (Cap.fixed_power ((Num.const Γ 16).add hy.packet.length) (Mixed.packet l).size)

theorem Reads.workspace_num (hy : Reads Γ y) (l : ℕ) :
    Num Γ (fun t => (y t).workspace l) :=
  ((((Num.const Γ 16).add hy.packet.length).add (Num.const Γ 2)).add
    (Cap.fixed_power (hy.capacity_num l) 8)).add
      (Cap.fixed_power ((hy.capacity_num l).add (Num.const Γ 2)) 5)

variable (main : GI.CFSG) (z : x.OrdinaryAt l)

include main

theorem fits : z.job.measure ≤ x.capacity l :=
  Track.measure main z.reached z.compact

theorem message_size : (message z).length ≤ x.workspace l := by
  have hv : (visiblePacket z.frame).length ≤ (x.capacity l)^8 :=
    (GI.Quartic.Large.visible_bound z.frame).trans (Nat.pow_le_pow_left (fits main z) _)
  rw [message,List.length_cons,List.length_append,Codec.nat_length,workspace]
  omega

theorem answer_size (a : z.job.Reply) (ha : z.job.Good a) :
    (z.job.encodeReply a).length ≤ x.workspace l :=
  (z.job.reply_size a ha).trans ((Nat.pow_le_pow_left
    (Nat.add_le_add_right (z.job.degree_le_measure.trans (fits main z)) 2) 5).trans
      (Nat.le_add_left _ _))

end Job

end GI.LogSquared.Wide.Wire
end
