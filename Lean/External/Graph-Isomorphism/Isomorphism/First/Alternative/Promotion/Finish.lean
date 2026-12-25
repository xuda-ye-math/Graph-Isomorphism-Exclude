module

public import Isomorphism.First.Alternative.Promotion.Ambient
public import Isomorphism.First.Alternative.Promotion.Expand

@[expose] public section

/-!
# The two ends of terminal promotion

At entry the original request is separated into its visible
components. At exit the shortened base builds the exact registered
table. The promoted payload and the register vector occupy distinct
ports, and all remaining local workspace is released.
-/

noncomputable section
namespace GI.RAM.FrameTable.Promotion

open GI.Faithful

variable {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p) (k : ℕ)

structure Layout (k : ℕ) (s : State) : Prop where
  free : Free s
  spare : Spare k s
  h₂₀ : s.reg 20 = key t.cell
  h₂₁ : s.reg 21 = []
  h₂₂ : s.reg 22 = []
  h₂₃ : s.reg 23 = []
  h₂₄ : s.reg 24 = []

def start := Program.seq split (.seq (move 21 0) expand)

theorem start_run (s : State) (hs : Layout t k s) :
    RunsTo start ((s.set 21 (list (kernel t))).set 0 x.payload.encode)
      ((saved x s).set 0 (list (blocks t))) (1220*allowance x.degree) := by
  have ha := split_run x _ (hs.free.set (i := 21) (by decide) (list (kernel t)))
    hs.h₂₂ hs.h₂₃ hs.h₂₄
  rw [saved, State.swap_set _ (show 21 ≠ 24 by decide),State.swap_set _ (show 21 ≠ 22 by decide),
    State.swap_set _ (show 21 ≠ 23 by decide)] at ha
  have ht := saved_free x hs.free
  have hm := move_empty (saved x s) (show 21 ≠ 0 by decide) (by decide) (by decide)
    (list (kernel t)) hs.h₂₁ (ht 0 (by decide)) (ht 19 (by decide))
  have he := expand_run t _ ht hs.h₂₀
  apply (ha.seq (hm.seq he)).mono
  have hl := short_size _ (kernel_count t)
  have hn := width_ge (n := x.degree)
  have hw := width_le (n := x.degree)
  omega

def deliver := Program.seq (clear 24) (.seq assemble (move 23 0))

theorem deliver_run (s : State) (hs : Layout t k s) :
    RunsTo deliver ((held t s).set 0 (list (roots t.frame)))
      ((s.set 0 t.promote.payload.encode).set 1 (installedVector t.frame))
      (820*allowance x.degree) := by
  let ps := list (roots t.frame)
  have hc := clear_exec ((held t s).set 0 ps) 24 (Codec.nat.put x.degree) rfl
  rw [held,header,State.swap_set _ (show 0 ≠ 24 by decide),
    State.swap_set _ (show 23 ≠ 24 by decide),State.set_set,
    State.set_eq _ hs.h₂₄,Codec.nat_length] at hc
  have he := install_run_terminal t _ (hs.free.set (i := 23) (by decide) t.promote.payload.encode)
    hs.h₂₀
  rw [State.swap_set _ (show 23 ≠ 1 by decide)] at he
  have hm := move_empty (s.set 1 (installedVector t.frame)) (show 23 ≠ 0 by decide)
    (by decide) (by decide) t.promote.payload.encode hs.h₂₃ (hs.free 0 (by decide))
    (hs.free 19 (by decide))
  rw [State.swap_set _ (show 1 ≠ 0 by decide)] at hm
  apply (hc.within.seq (he.seq hm)).mono
  have hl := payload_length t
  have hn := width_ge (n := x.degree)
  have hw := width_le (n := x.degree)
  omega

def complete (k : ℕ) := Program.seq (move 21 0) (.seq (shrink k) deliver)

theorem complete_run (s : State) (hs : Layout t k s) :
    RunsTo (complete k) ((held t s).set 21 (list (blocks t)))
      ((s.set 0 t.promote.payload.encode).set 1 (installedVector t.frame))
      ((coefficient k+840)*work x.degree) := by
  have hf : Free (held t s) := (hs.free.set (by decide) _).set (by decide) _
  have hh : Spare k (held t s) := (hs.spare.set (by decide) _).set (by decide) _
  have hm := move_empty (held t s) (show 21 ≠ 0 by decide) (by decide) (by decide)
    (list (blocks t)) hs.h₂₁ (hf 0 (by decide)) (hf 19 (by decide))
  have hb := (blocks_count t).trans (Nat.le_add_right _ (x.degree^2))
  have hc := shrink_run k (blocks t) (held t s) rfl (hf 4 (by decide)) hh hb
  rw [kernel_eq] at hc
  have he := deliver_run t k s hs
  apply (hm.seq (hc.seq he)).mono
  have hl := raw_size (blocks t) hb
  have hu := width_le (n := x.degree)
  have hw := allowance_le x.degree
  have hn := work_ge x.degree
  rw [Nat.add_mul]
  omega

end GI.RAM.FrameTable.Promotion
