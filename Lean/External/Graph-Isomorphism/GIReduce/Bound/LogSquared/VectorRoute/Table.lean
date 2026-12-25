module

public import GIReduce.Bound.LogSquared.VectorRoute.Batch

@[expose] public section

/-!
# Validating the restricted vector table before comparing on the whole group
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorRoute
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

variable (C : N.Restriction) (B : Linear C.child R c w u work calls)
    (x : N.VectorPair) (f : Inputs R c w u)
    (hg : GammaHat d N.G) (hb : N.Bounds n)
    (A : Equations.Service (N := N) (N.available hg) R c w u (n^12) v t)

variable (Y : C.Grid)

def finish : Dialogue R c w u N.Raw :=
  if h : C.passes Y hg = true then
    (A _ ((C.small Y hg hb h).measure hb hg)).body
  else .done none

theorem finish_price :
    (finish C hg hb A Y).localCost f ≤ v ∧ ((finish C hg hb A Y).requests f).length ≤ t := by
  rw [finish]
  split
  · rename_i h
    exact (A _ ((C.small Y hg hb h).measure hb hg)).priced f
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem finish_good (hs : N.action.Simple) (hy : C.GoodGrid x.source x.target Y)
    (hf : Checks f (finish C hg hb A Y)) : x.Good ((finish C hg hb A Y).run f) := by
  have hp := C.pass_of_good x.source x.target Y hg hy
  rw [finish,dite_eq_left hp] at hf ⊢
  have he := (A _ ((C.small Y hg hb hp).measure hb hg)).exact f hf
  refine ⟨he.1.trans (C.checked_exact x.source x.target Y hg hs hy hp),?_⟩
  rw [Nat.card_eq_fintype_card,← sq]
  exact he.2


end GI.LogSquared.Wide.VectorRoute
end
