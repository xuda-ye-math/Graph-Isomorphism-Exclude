module

public import GIReduce.Bound.LogSquared.Wide.Cells
public import GIReduce.LogSquared.Tables.Interface

@[expose] public section

/-!
# Use the actual split frame at both leaves of the table algorithm

The base data travel down the subgroup chain. The intersection degree
bound remains a property of the original frame and the row limit.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}
open GI.Bound GI.Faithful.Ordinary
variable {j : Internal d} {F : Frame j} {c : Rules} {w N t : ℕ}
    {C : Base d (width d w) μ}

def channel (F : Frame j) (c : Rules) (w N : ℕ) : Star.Interface d where
  Index := Packet F c w
  response r := r.val.Reply
  good r := r.val.Good
  size _ _ r := r.val.sourceDegree ≤ N^3
  mono _ h := h

def Room.port (h : Room F c w C N t) (hg : GammaHat d L) :
    Star.Port (channel F c w N) t μ where
  classBound := hg
  star := by
    intro X inst i k s n m R ρ σ p a x u l hl hw hf rels hr
    have room := h.pull i
    exact
      { query := room.step R p a x u l hl hg hf hw rels
        compact := fun f => (room.step_trace R p a x u l hl hg hf hw rels f).1
        budget := fun f _ => (room.step_trace R p a x u l hl hg hf hw rels f).2
        correct := fun f hx => room.step_exact R p a x u l hl hg hf hw rels hr f hx.1 hx.2 }
  common := by
    intro X inst i k s R rels hr x y
    have room := h.pull i
    exact
      { query := room.meet R rels x y
        compact := fun f => (room.meet_trace R rels x y f).1
        budget := fun f _ => (room.meet_trace R rels x y f).2
        correct := fun f hx => room.meet_exact R rels hr x y f hx.1 hx.2 }

end GI.LogSquared.Wide
