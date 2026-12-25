module

public import GIReduce.Bound.LogSquared.VectorRoute.Direct
public import GIReduce.Bound.LogSquared.OrbitCell.Bounds
public import GIReduce.Bound.LogSquared.OrbitCell.Match

@[expose] public section

/-!
# Local permutation degree is inherited by the final restriction
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.OrbitCell
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track Equations VectorRoute
variable {d w u a b k m e work calls s n p t v : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

open GI.LogSquared.Central
abbrev Leaf (_y : Track.Ticket R e) (c : Rules) (w u work calls : ℕ) :=
  ∀ {p n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d), GammaHat d N.G →
    N.Bounds n → n ≤ Cost.extent j e ^ 130 →
    Fintype.card P ≤ Focused.Early.letters R →
    Chief.FromCover N n → N.Chief →
    Linear N R c w u work calls

variable (y : Track.Ticket R e) (D : OrbitCell.Leaf y c w u work calls)
    (hg : GammaHat d N.G) (hb : N.Bounds n) (hn : n ≤ Cost.extent j e ^ 130)
    (hl : Fintype.card P ≤ Focused.Early.letters R) (ho : Chief.FromCover N n)
    (L : GI.Vector.Affine.Frame.Chief.Descent N)

def child : Linear L.last.child R c w u work calls :=
  D _ (L.last.group_bound hg) (L.last.bounds hb) hn
    hl (Central.source L.last ho) L.series

def procedure (hs : N.action.Simple) (hp : 0 < N.dimension)
    (A : Equations.Service (N := N) (N.available hg) R c w u (n^12) v t) (fee : ℕ) :
    Linear N R c w u ((GI.Vector.Affine.Frame.Chief.descend N hs hp).charge + fee + (N.dimension^2*work+v))
      (N.dimension^2*calls + t) :=
  let Z := GI.Vector.Affine.Frame.Chief.descend N hs hp
  VectorRoute.recover Z.last (OrbitCell.child y D hg hb hn hl ho Z) hg hb A hs (Z.charge + fee)


end GI.LogSquared.Wide.OrbitCell
end
