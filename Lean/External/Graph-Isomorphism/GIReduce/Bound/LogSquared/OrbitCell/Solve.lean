module

public import GIReduce.Bound.LogSquared.OrbitCell.Linear

@[expose] public section

/-!
# The full affine computation on a local permutation representation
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


open Focused
variable (main : GI.CFSG) (y : Track.Ticket R e)
    (A C : Monomial) (hw : Early.required e ≤ w) (hu : Early.sources e w ≤ u)
    (fee : ℕ) (r : Tables.Rates) (he : max GI.LogSquared.Models.orderPower 32 ≤ w+1)
    (hf : fee ≤ Cost.workFee j b) (hr : tablePower e ≤ w)


variable (hd : 5 ≤ d)
    (D : OrbitCell.Leaf y (Early.rules e w A C) w u (Cost.workFee j m) (Cost.limit j t))


variable {M : GI.Vector.Affine.Frame.{0,0} p (Fin s) d}

def cellCost (e : ℕ) (r : Tables.Rates) (w b m : ℕ) :=
  topWork r w b (vectorWork e r w b m)

def cellCount (r : Tables.Rates) (w t : ℕ) := topCalls r w (topCalls r w t)

def solve (x : GI.Vector.Affine.Job M) (T : Numbered d s M.G)
    (hg : GammaHat d M.G) (hb : M.Bounds n) (hn : n ≤ Cost.extent j e ^ 130)
    (hl : s ≤ Early.letters R) (ho : Chief.FromCover M n)
    (hs : M.action.Simple) (hp : 0 < M.dimension)
    (ht : T.gens.length = M.gens.length) :
    Solution x R (Early.rules e w A C) w u (Cost.workFee j (cellCost e r w b m))
      (Cost.limit j (cellCount r w t)) := by
  let H := OrbitCell.original (hd := hd) (M := M) main y A C hw hu fee r he hf hr T hl
  let L := linear main y A C hw hu fee r he hf hr hd D hg hb hn
    ((Fintype.card_fin s).le.trans hl) ho hs hp
  have hsize := (Fintype.card_fin s).ge.trans (hb.degree.trans (within hn (by decide)))
  exact (projectedSolve x T L H fee main hs hb hn ht).price
    (work_at fee r hf hr hsize) (calls_bound r hr _)


end GI.LogSquared.Wide.OrbitCell
end
