module

public import Isomorphism.First.Alternative.Ordinary.Key

@[expose] public section

/-!
# The whole frame in the terminal wire format

A fixed program reads an internal presentation and prefixes its exact
key and installed lift vector. It needs only registers 1 through 15
and does not inspect any saved continuation.
-/

namespace GI.RAM.FrameTable.Single

open GI.Faithful GI.Faithful.Ordinary Driver

def attach := Program.seq oneKey (.seq (Promotion.enclose 1) (Promotion.enclose 8))

theorem attach_run {n : ℕ} (o : Fin n → Fin 1) (s : State) (v rest : Bits) (hs : free s)
    (h : s.reg 0 = Codec.nat.put n ++ rest) :
    RunsTo attach (s.set 1 v) (s.set 0 (Promotion.wrap (Promotion.key o) v (s.reg 0)))
      (17*v.length+83*n+103) := by
  let a := Promotion.key o
  have ha := oneKey_run o (s.set 1 v) rest h (hs 2 (by decide) (by decide))
    (hs 4 (by decide) (by decide)) (hs 8 (by decide) (by decide)) (hs 11 (by decide) (by decide))
  rw [State.swap_set _ (show 1 ≠ 8 by decide)] at ha
  have hb := Promotion.enclose_run (s.set 8 a) (show 1 ≠ 0 by decide) (by decide)
    (hs 1 (by decide) (by decide)) (hs 4 (by decide) (by decide)) v
  rw [State.set_other _ (show 0 ≠ 8 by decide),State.swap_set _ (show 8 ≠ 0 by decide)] at hb
  have hc := Promotion.enclose_run (s.set 0 (frame v ++ s.reg 0)) (show 8 ≠ 0 by decide)
    (by decide) (hs 8 (by decide) (by decide)) (hs 4 (by decide) (by decide)) a
  rw [State.set_here,State.set_set] at hc
  have hl : a.length = 2*n+3 := key_length o
  exact (ha.seq (hb.seq hc)).mono (by omega)

def prepare := Program.seq preserving attach

variable {d : ℕ} (j : Internal d)

def word := Promotion.wrap (Promotion.key (whole j).owner) (installedVector (whole j))
  j.payload.encode

theorem word_length : (word j).length ≤ 16*j.measure^3 := by
  have hv := vector_size j
  have hm : j.payload.encode.length ≤ j.measure := Nat.le_add_left _ _
  have hn := j.degree_le_measure
  have h₁ := Nat.le_self_pow (by decide : 3 ≠ 0) j.measure
  have h₂ := Nat.pow_le_pow_left hm 3
  have h₃ := j.min_measure
  have hk : (Promotion.key (whole j).owner).length = 2*j.degree+3 :=
    key_length (n := j.degree) (whole j).owner
  rw [word,Promotion.wrap_length,hk]
  omega

theorem prepare_run (s : State) (hs : free s) (h₁₅ : s.reg 15 = []) (hi : s.reg 0 = j.payload.encode) :
    RunsTo prepare s (s.set 0 (word j)) (4450*j.measure^3) := by
  have h := preserves j s hs h₁₅ hi
  have g := attach_run (n := j.degree) (whole j).owner s (installedVector (whole j))
    ((Payload.bodyCodec j.degree).put j.payload.data) hs hi
  rw [hi] at g
  have hv := vector_size j
  have hm : j.payload.encode.length ≤ j.measure := Nat.le_add_left _ _
  have hn := j.degree_le_measure
  have h₁ := Nat.le_self_pow (by decide : 3 ≠ 0) j.measure
  have h₂ := Nat.pow_le_pow_left hm 3
  have h₃ := j.min_measure
  exact (h.seq g).mono (by omega)

end GI.RAM.FrameTable.Single
