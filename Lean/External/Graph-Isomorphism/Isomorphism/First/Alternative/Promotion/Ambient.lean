module

public import Isomorphism.First.Alternative.Promotion.Join
public import Isomorphism.First.Alternative.Promotion.Shorten

@[expose] public section

/-!
# Forming the promoted payload

Retain the exact shortened ambient list and the unaltered cosets.
The saved enlarged base still needs its separate compression.
-/

noncomputable section
namespace GI.RAM.FrameTable.Promotion

open GI.Faithful

def pack := Program.seq (move 0 23) (copy 24 23 4)

theorem pack_run {n : ℕ} (s : State) (hs : Free s)
    (h : s.reg 24 = Codec.nat.put n) (v w : Bits) :
    RunsTo pack ((s.set 23 w).set 0 v) (s.set 23 (Codec.nat.put n ++ (v ++ w)))
      (10*v.length + 13*(n+1) + 7) := by
  have hm := move_to (s.set 23 w) (show 0 ≠ 23 by decide) (by decide) (by decide)
    v (hs 0 (by decide)) (hs 19 (by decide))
  rw [State.set_here,State.set_set] at hm
  have hc := copy_exec (s.set 23 (v ++ w)) (show 24 ≠ 23 by decide)
    (show 24 ≠ 4 by decide) (by decide) (hs 4 (by decide))
  rw [State.set_here,State.set_other _ (show 24 ≠ 23 by decide),h,
    State.set_set,Codec.nat_length] at hc
  exact (hm.seq hc).within.mono (by omega)

variable {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p) (k : ℕ)

def header (x : Faithful.Input d) (s : State) := s.set 24 (Codec.nat.put x.degree)

def held (s : State) := (header x s).set 23 t.promote.payload.encode

def promote (k : ℕ) := Program.seq duplicate (.seq (shrink k) pack)

theorem promote_run (s : State) (hs : Free s) (he : Spare k s)
    (h₂₁ : s.reg 21 = []) (h₂₂ : s.reg 22 = []) :
    RunsTo (promote k) ((saved x s).set 0 (list (blocks t)))
      ((held t s).set 21 (list (blocks t))) ((coefficient k + 100)*work x.degree) := by
  let u := header x s
  let v := u.set 23 (false :: cosets x)
  let b := list (blocks t)
  let y := (u.set 21 b)
  let r := blocks t ++ ambient x
  have hu : Free u := hs.set (by decide) _
  have hv : Free v := hu.set (by decide) _
  have hm := duplicate_run (blocks t) (ambient x) v hv h₂₁ h₂₂ (raw_count t)
  have hh : Spare k (v.set 21 b) :=
    ((he.set (by decide) _).set (by decide) _).set (by decide) _
  have hf := shrink_run k r (v.set 21 b) rfl (hs 4 (by decide)) hh (raw_count t)
  have ho := pack_run (n := x.degree) y (hu.set (by decide) _) rfl
    (list (compressGenerators r)) (false :: cosets x)
  unfold y at ho
  rw [State.swap_set _ (show 21 ≠ 23 by decide)] at ho
  have hr := hm.seq (hf.seq ho)
  rw [State.swap_set _ (show 21 ≠ 23 by decide)] at hr
  rw [saved,State.swap_set _ (show 22 ≠ 23 by decide),held,payload]
  apply hr.mono
  have hw : (list (compressGenerators r)).length ≤ width x.degree := by
    apply short_size
    rw [pow_two]
    exact Window.Compact.short_count _
  have hn := width_ge (n := x.degree)
  have hc := width_le.trans (allowance_le x.degree)
  rw [Nat.add_mul]
  omega

end GI.RAM.FrameTable.Promotion
