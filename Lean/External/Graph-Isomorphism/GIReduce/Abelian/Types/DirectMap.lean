module

public import GIReduce.Abelian.Types.Cover

@[expose] public section

/-!
# Top values and lifts on every direct request
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.Abelian.Preliminary GI.Faithful

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q) (C : D.Chart N.action)

variable [DecidableEq P] {m : ℕ} (R : Numbered d m Q) (b : Tables.Answer (listGroup s))

theorem direct_read (z : D.synchronized N.action) :
    (directChart N s hs hn D C R b).top (C.map.rangeRestrict z) = D.outer N.action z := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  simp only [directChart,directTop,ChartAnswer.readTop_apply]

variable (v : Request C.map.range)

def directLifts : Lifts (directChart N s hs hn D C R b).top v.left :=
  Lifts.compute C.map.range.subtype R.action C.map.range.subtype_injective R.injective _ v.first

theorem direct_lifts_length :
    (directLifts N s hs hn D C R b v).kernel.length ≤ v.first.length + (m+C.width)*(C.width+m) :=
  Lifts.kernelList_length C.map.range.subtype R.action C.map.range.subtype_injective _ v.first

end GI.Vector.Affine.Frame.Types
