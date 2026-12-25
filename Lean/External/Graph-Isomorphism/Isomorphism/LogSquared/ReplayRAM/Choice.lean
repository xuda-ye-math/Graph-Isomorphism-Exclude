module

public import Isomorphism.LogSquared.ReplayRAM.Only
public import Isomorphism.LogSquared.ReplayRAM.Leaf
public import Isomorphism.LogSquared.Feedback.Switch

@[expose] public section

/-! # A single local port for the projector and the degree cutoff -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace ProgramPath

variable {A : Source} {k : ℕ} {B : ProgramPath A}

namespace Tools

variable (T : Tools B k) {p : Program}

def limit (v : Visit) := T.size v + (A.radius v.d + 2)^5
def cost (v : Visit) := T.time v + (1 + (2*v.d+3) + scale v.d ^ A.base.fee)

theorem limit_paid : Paid Visit.size Visit.d T.limit := by
  have radius : Paid Visit.size Visit.d (fun v => A.radius v.d) :=
    ((Paid.scale _ _).pow _).mono fun v =>
      Nat.pow_le_pow_left (Scales.mk v.d).degree_le_P _
  exact T.sized.add ((radius.add (Paid.const _ _ 2)).pow 5)

theorem cost_paid : Paid Visit.size Visit.d T.cost := by
  let c := Paid.const Visit.size Visit.d
  have s := Paid.scale Visit.size Visit.d
  have d : Paid Visit.size Visit.d Visit.d :=
    s.mono fun v => (Nat.le_add_right _ 2).trans (Scales.mk v.d).degree_le_P
  exact T.paid.add (((c 1).add (((c 2).mul d).add (c 3))).add (s.pow _))

theorem choose (leaf : LogSquaredWindow.Implements (k+2+64) A.base p)
    (v : Visit) (q r : Bits) (h : (⟨true,q,r⟩ : Event) ∈ B.path v) :
    ∃ b u, q = b :: u ∧ u.length ≤ T.limit v ∧
      Charge (if b then T.p else short (k+2) p) (k+2) (header v.d u) r (T.cost v) := by
  rcases origin v h with ⟨u,rfl,hu⟩ | ⟨j,hj,rfl,rfl⟩
  · obtain ⟨len,call⟩ := T.use v u r hu
    exact ⟨true,u,rfl,len.trans (Nat.le_add_right _ _),fun s hs hc =>
      (call s hs hc).mono (Nat.le_add_right _ _)⟩
  have l := (Nat.le_add_left _ 16).trans (j.compressed_size j.compact)
  have le := l.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hj 2) 5)
  exact ⟨false,_,rfl,le.trans (Nat.le_add_left _ _),fun s hs hc =>
    (short_run leaf j hj s hs hc).mono (Nat.le_add_left _ _)⟩

end Tools
end ProgramPath

end GI.LogSquared.Replay
end
