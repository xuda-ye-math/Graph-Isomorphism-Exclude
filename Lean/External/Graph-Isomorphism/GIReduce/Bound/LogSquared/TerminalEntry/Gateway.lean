module

public import GIReduce.Bound.LogSquared.TerminalEntry.Capacity

@[expose] public section

/-!
# A common carrier for ordinary rows and extra label columns
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.TerminalEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Homogeneous.Relative GI.Faithful.Ordinary.Frame.Quartic.Threshold
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u} (S : A.LiftList C)
variable {G L : Type} [Group G] [Group L] {s k : ℕ}
    {D : Numbered k s G} {μ : G →* L} (T : Terminal.Hint d D μ)
    {n : ℕ}

structure Gateway (T : Terminal.Hint d D μ) (R : Frame j) (c : Rules) (l t n : ℕ) : Prop where
  cap : Gate.Cap j (2*n) t
  ordinary : Room R c l (base T (GI.Tables.noExtra d) (MonoidHom.id G) 1 (plain μ) l)
    (2*n) (width d l)
  labels (Z : LocalBase d) : Z.degree ≤ Labels.allowance d n →
    Room R c l (base (ν := μ.prodMap (MonoidHom.id Z.group)) T Z (MonoidHom.fst G Z.group) (MonoidHom.snd G Z.group) (product μ Z) l)
      (2*n) (width d l)

def Gateway.port {T : Terminal.Hint d D μ} (h : Gateway T R c l t n) :
    Star.Port (channel R c l (2*n)) (width d l) μ :=
  h.ordinary.port T.bounded

theorem Gateway.free {T : Terminal.Hint d D μ} (h : Gateway T R c l t n) :
    h.port.NoSurcharge := TerminalEntry.free h.ordinary T.bounded

open Focused
variable (main : GI.CFSG) (path : Track.Reaches R e A.profile)
    (hn : N.Bounds (VectorEntry.size j e)) (hl : required e ≤ l)
    (W Q : Monomial) (hw : Early.required e ≤ l) (hu : Early.sources e l ≤ t)

include main path hn hl hw hu in
theorem gateway : Gateway S.terminal R (Early.rules e l W Q) l t (Origin.size j l l) where
  cap := (Early.ready R W Q hw hu).cap
  ordinary := channel_room S main path hn hl W Q hw hu _ _ _ (plain A.denote) (Nat.zero_le _)
  labels Z hz := channel_room S main path hn hl W Q hw hu Z (MonoidHom.fst N.G Z.group) (MonoidHom.snd N.G Z.group) (product A.denote Z) hz

end GI.LogSquared.Wide.TerminalEntry
end
