module

public import Isomorphism.SingleExponential.Projection.Chief.Packet
public import Isomorphism.SingleExponential.Projection.Walk.Bounds

@[expose] public section

/-!
# A single size bound for the call, the answer and the suspended packet
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential.Chief

open GI.Faithful GI.Faithful.Layer GI.Tables
open GI.SingleExponential (workScale degree_le_work)
open GI.SingleExponential.Inflation (capacity enough parameter_le packetExponent directExponent charge_bound reply_bits)

open GI.RAM.QuarticProjection.SingleExponential.Inflation (ShortAt payload_bound)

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
  rw [Case.expanded,Case.tail,List.length_append,List.length_append] at r
  omega

theorem scale : workScale x.d + 1 ≤ m := by
  have r := h.expanded
  rw [Case.expanded,List.length_append,Codec.nat_length] at r
  omega

end Room

def exponent (i e : ℕ) := 16 + directExponent i e + packetExponent i * 5

theorem room (x : Case) (i e : ℕ) (h : SmallIndex i x.N x.t)
    (he : x.t.J.cyclicLifts = []) (hz : ShortAt x.z) :
    Room x e (capacity x.d i x.N ^ exponent i e) := by
  let C := capacity x.d i x.N
  have hN := x.t.min_measure.trans h.1
  have hC : 16 ≤ C := enough i hN
  have h₂ : 2 ≤ C := by omega
  have h₁ := Size.one (show 1 ≤ C by omega)
  have hp : workScale x.d ≤ C := parameter_le i hN
  have hd := (degree_le_work x.hd).trans hp
  have hw : (x.result e).2 ≤ C^(directExponent i e) :=
    charge_bound x.main x.hd x.w h he x.start e
  have hr : (x.response e).length ≤ C^(packetExponent i * 5) :=
    reply_bits x.main x.hd x.w h he x.start _ (GI.Enumeration.Window.solve_correct e x.child)
  have hi : x.input.length ≤ C^12 := payload_bound h x.B x.U x.z hz
  refine ⟨hd.trans (Nat.le_self_pow (by unfold exponent; omega) _),
    ?_, Size.up h₂ (Size.plus h₂ hr h₁) (by unfold exponent; omega),
    Size.up h₂ hw (by unfold exponent; omega)⟩
  have ht : x.tail.length ≤ C^13 := by
    rw [Case.tail,List.length_append,Codec.nat_length]
    exact Size.plus h₂ (Size.one (show x.d+1 ≤ C by omega)) hi
  rw [Case.expanded,List.length_append,Codec.nat_length]
  exact Size.up h₂ (Size.plus h₂ (Size.plus h₂ (Size.plus h₂ (Size.one hp) h₁) ht) h₁)
    (by unfold exponent; omega)

end GI.RAM.QuarticProjection.SingleExponential.Chief
