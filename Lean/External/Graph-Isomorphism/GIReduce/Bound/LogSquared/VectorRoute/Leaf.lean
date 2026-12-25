module

public import GIReduce.Bound.LogSquared.VectorRoute.Direct

@[expose] public section

/-!
# The remaining homogeneous input on a bounded permutation source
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

open GI.LogSquared.Central
variable (C : N.Restriction)

omit [DecidableEq P] in
theorem order :
    Nat.clog 2 (Nat.card C.child.G) ≤ Nat.clog 2 (Nat.card N.G) :=
  Nat.clog_mono_right _ (Nat.card_le_card_of_injective _ C.faithful)

abbrev Leaf (y : Track.Ticket R e) (c : Rules) (w u work calls : ℕ) :=
  ∀ {p n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d), GammaHat d N.G →
    N.Bounds n → n ≤ Cost.extent j e ^ 130 →
    Nat.clog 2 (Nat.card N.G) ≤ y.frame.topLog →
    Chief.FromCover N n → N.Chief →
    Linear N R c w u work calls

variable (y : Track.Ticket R e) (D : Leaf y c w u work calls)
    (hg : GammaHat d N.G) (hb : N.Bounds n) (hn : n ≤ Cost.extent j e ^ 130)
    (hl : Nat.clog 2 (Nat.card N.G) ≤ y.frame.topLog) (ho : Chief.FromCover N n)
    (L : GI.Vector.Affine.Frame.Chief.Descent N)

def child : Linear L.last.child R c w u work calls :=
  D _ (L.last.group_bound hg) (L.last.bounds hb) hn
    ((order L.last).trans hl) (Central.source L.last ho) L.series

def procedure (hs : N.action.Simple) (hp : 0 < N.dimension)
    (A : Equations.Service (N := N) (N.available hg) R c w u (n^12) v t) (fee : ℕ) :
    Linear N R c w u ((GI.Vector.Affine.Frame.Chief.descend N hs hp).charge + fee + (N.dimension^2*work+v))
      (N.dimension^2*calls + t) :=
  let Z := GI.Vector.Affine.Frame.Chief.descend N hs hp
  recover Z.last (child y D hg hb hn hl ho Z) hg hb A hs (Z.charge + fee)


end GI.LogSquared.Wide.VectorRoute
end
