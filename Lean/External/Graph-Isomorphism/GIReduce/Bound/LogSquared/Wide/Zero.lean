module

public import GIReduce.Bound.LogSquared.Wide.Ticket

@[expose] public section

/-!
# A terminal top request at a descendant

When the ordinary mass vanishes, the denominator is the whole
kernel. Thus the root only needs room for the descendant's top.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

namespace Zero
open Stair
variable {v : Internal d} (H : Frame v) (hd : 5 ≤ d)
    (hz : H.taskMass = 0)

private theorem quotient_size {G : Type} [Group G] {U V : Subgroup G} (h : U = V) :
    Nat.card (G ⧸ U) = Nat.card (G ⧸ V) := by rw [h]

include hz in
theorem top : (question H hd).pureTop.topLog = H.topLog := by
  have ht : (route H hd).last.group = H.kernel :=
    le_antisymm (route H hd).contained ((H.mass_zero.mp hz).le.trans (route H hd).ascending)
  exact congrArg (Nat.clog 2) (quotient_size (G := v.cover.group) ht)

structure Space (F : Frame j) (c : Rules) (u : ℕ) (H : Frame v) : Prop where
  bits : v.measure^packetExponent ≤ c.prices.bits.eval (scale d) j.measure
  ambient : H.topLog ≤ F.scale*c.ambient.eval (d+2) (Nat.clog 2 j.measure+1)
  index : F.topLog = 0 → H.topLog ≤ (d+2+Nat.clog 2 j.measure)^c.index
  compact : j.Compact → d+2+(v.measure^packetExponent)^3 ≤ (d+2+j.degree)^u

variable (S : Space F c u H) (w : ℕ)

include hz S in
theorem allowed : Allowed F c w (lift w (question H hd).pureTop) := by
  refine ⟨lift_class _ _,(Stair.length H hd).trans S.bits,?_,?_,?_⟩
  · exact (top H hd hz).le.trans S.ambient
  · exact Nat.mul_pos (Nat.succ_pos _) (c.base.pos (by omega) (Nat.succ_pos _))
  intro hf
  change (question H hd).pureTop.J.logIndex ≤ _
  rw [index_eq,upper_eq,top H hd hz]
  exact S.index hf

def packet (hz : H.taskMass = 0) (S : Space F c u H) (w : ℕ) : Limited F c w u :=
  ⟨⟨_,allowed H hd hz S w⟩,fun hj => (Nat.add_le_add_left
    ((Nat.le_add_right _ 2).trans ((question H hd).pureTop.source_le.trans
      (Nat.pow_le_pow_left (Stair.length H hd) 3))) _).trans (S.compact hj)⟩

end Zero
end GI.LogSquared.Wide
end
