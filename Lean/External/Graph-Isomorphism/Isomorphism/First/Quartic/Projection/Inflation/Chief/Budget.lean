module

public import Isomorphism.First.Quartic.Projection.Inflation.Chief.Packet
public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Bounds

@[expose] public section

/-!
# A single size bound for the call, the answer and the suspended packet
-/

namespace GI.RAM.QuarticProjection.Inflation.Chief

open GI.Faithful GI.Faithful.Layer GI.Tables
open GI.Quartic (requestScale request_le_work degree_le_request)
open GI.Quartic.Inflation (capacity enough parameter_le directExponent charge_bound reply_bits)

structure Room (x : Case) (e m : ℕ) : Prop where
  parameter : x.d + 2 ≤ m
  expanded : x.expanded.length + 1 ≤ m
  reply : (x.response e).length + 1 ≤ m
  work : (x.result e).2 ≤ m

namespace Room

variable {x : Case} {e m : ℕ} (h : Room x e m)

include h

theorem positive : 0 < m := (Nat.succ_pos _).trans_le h.expanded

theorem input : x.input.length + 1 ≤ m := by
  have r := h.expanded
  rw [Case.expanded,List.length_append] at r
  omega

theorem scale : requestScale x.d + 1 ≤ m := by
  have r := h.expanded
  rw [Case.expanded,List.length_append,Codec.nat_length] at r
  omega

end Room

def exponent (i e : ℕ) := 14 + directExponent i e

theorem room (x : Case) (i e : ℕ) (hd : 5 ≤ x.d) (h : BeyondPowers i x.N x.t)
    (he : x.t.J.cyclicLifts = []) (hz : ShortAt x.z) :
    Room x e (capacity x.d i x.N ^ exponent i e) := by
  let C := capacity x.d i x.N
  have hN := x.t.min_measure.trans h.1.1.1.1
  have hC : 16 ≤ C := enough i hN
  have h₂ : 2 ≤ C := by omega
  have h₁ := Size.one (show 1 ≤ C by omega)
  have hp : requestScale x.d ≤ C := (request_le_work _).trans (parameter_le _ hN)
  have hw : (x.result e).2 ≤ C^(directExponent i e) :=
    charge_bound hd h.1.1.1 he x.w x.start e
  have hr : (x.response e).length ≤ C^5 :=
    reply_bits hd h.1.1.1 he x.w x.start _ (GI.Quartic.Window.solve_correct e x.child)
  have hi : x.input.length ≤ C^12 := payload_bound hd h x.B x.U x.z hz
  refine ⟨((degree_le_request hd).trans hp).trans (Nat.le_self_pow (by unfold exponent; omega) _),
    ?_, Size.up h₂ (Size.plus h₂ hr h₁) (by unfold exponent; omega),
    Size.up h₂ hw (by unfold exponent; omega)⟩
  rw [Case.expanded,List.length_append,Codec.nat_length]
  exact Size.up h₂ (Size.plus h₂ (Size.plus h₂ (Size.plus h₂ (Size.one hp) h₁) hi) h₁)
    (by unfold exponent; omega)

end GI.RAM.QuarticProjection.Inflation.Chief
