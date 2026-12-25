module

public import Isomorphism.First.Alternative.Kernel.Program

@[expose] public section

/-!
# The two framed fields expected by the promotion procedure

The saved header and selected generator list move to register zero
without disturbing the original payload suffix or the caller's data.
-/

noncomputable section
namespace GI.RAM.FrameTable.Kernel

open GI.Faithful Formula

def packet := Program.seq (Promotion.enclose 21) (Promotion.enclose 20)

def packetCost (n : ℕ) := 34*volume n + 23

theorem packet_poly : Poly packetCost :=
  ((Poly.const 34).mul volume_poly).add (Poly.const 23)

variable {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p)
    (k : ℕ) (s : State)

theorem packet_run (hs : Promotion.Ports k s) :
    RunsTo packet (Promotion.request t s) (s.set 0 (Promotion.input t))
      (packetCost x.degree) := by
  let g := Promotion.list (Promotion.kernel t)
  let a := Promotion.key t.cell
  have hb := Promotion.enclose_run ((s.set 20 a).set 0 x.payload.encode)
    (show 21 ≠ 0 by decide) (by decide) (hs.1 21 (by decide)) (hs.1 4 (by decide)) g
  rw [State.set_here,State.set_set,State.swap_set _ (show 20 ≠ 0 by decide)] at hb
  have ha := Promotion.enclose_run (s.set 0 (Driver.frame g ++ x.payload.encode))
    (show 20 ≠ 0 by decide) (by decide) (hs.1 20 (by decide)) (hs.1 4 (by decide)) a
  rw [State.set_here,State.set_set,State.swap_set _ (show 0 ≠ 20 by decide)] at ha
  rw [Promotion.request,State.swap_set _ (show 21 ≠ 0 by decide),
    State.swap_set _ (show 20 ≠ 0 by decide)]
  apply (hb.seq ha).mono
  have hg : g.length ≤ volume x.degree :=
    (Promotion.short_size _ (Promotion.kernel_count t)).trans (width_volume (by omega))
  have hk : a.length ≤ volume x.degree := key_size t
  unfold packetCost
  omega

def prepare (k : ℕ) := Program.seq (program k) packet

def prepareCost (k n : ℕ) := 1 + cost k n + packetCost n

theorem prepare_poly : Poly (prepareCost k) :=
  ((Poly.const 1).add (cost_poly k)).add packet_poly

theorem prepare_run (hs : Promotion.Ports k s) :
    RunsTo (prepare k) ((s.set 20 (Promotion.key t.cell)).set 0 x.payload.encode)
      (s.set 0 (Promotion.input (installed t))) (prepareCost k x.degree) :=
  (actual t k s hs).seq (packet_run (installed t) k s hs)

end GI.RAM.FrameTable.Kernel
