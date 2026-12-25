module

public import GIMachine.Auxiliary.SingleExponential.Components.Entry
public import GIReduce.Auxiliary.SingleExponential.Forest.Retain

@[expose] public section

/-!
# Fresh restricted entries with a translated target

Every new subgroup keeps the original letters and all five displayed
bases. The permitted lifts of its tail are explicit, so a word computed
from the ordered generator list can replace the original section value.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

namespace Entry

variable (e : Entry) (K : Subgroup e.G) (l : List K) (hl : listGroup l = ⊤)
    (z : e.G) (a b : e.Wˣ) (ha : e.P.allows z a) (hb : e.R.allows z b)

def restrict : Entry where
  p := e.p
  G := K
  X := e.X
  D := e.D
  π := e.π.comp K.subtype
  inj := e.inj.comp K.subtype_injective
  gens := l
  top := hl
  W := e.W
  P := e.P.reindex K.subtype
  R := e.R.reindex K.subtype
  V := e.V
  U := e.U
  L := e.L
  fixed := e.fixed.reindex K.subtype
  simpleRight := e.simpleRight
  simpleLeft := e.simpleLeft
  x := e.x
  y := ⟨_,e.fixed.toInvariant.back ha hb e.y.property⟩
  ambient := e.ambient
  vBasis := e.vBasis
  uBasis := e.uBasis
  lBasis := e.lBasis
  aBasis := e.aBasis
  bBasis := e.bBasis
  positive := e.positive

theorem restricted :
    (e.restrict K l hl z a b ha hb).goal = {g : K | g.val*z ∈ e.goal} := by
  apply Set.ext
  intro g
  exact (reindex_iff e.P e.R e.x.val (b.val * e.y.val * (a⁻¹).val) K.subtype g).trans
    (tail_iff ha hb).symm

theorem back :
    (fun g : K => g.val * z) '' (e.restrict K l hl z a b ha hb).goal = e.read.target K z := by
  rw [e.restricted]
  exact e.read.restore K z

theorem cost : (e.restrict K l hl z a b ha hb).dimension = e.dimension := rfl

theorem degree_eq : (e.restrict K l hl z a b ha hb).degree = e.degree := rfl

end Entry

structure Pending where
  e : Entry
  parent : ℕ
  orbit : ℕ
  ht : 2 ≤ orbit
  small : orbit * e.dimension^2 ≤ parent^2
  room : e.ambient.1 ≤ parent^12

namespace Pending

open GI.Auxiliary.SingleExponential.Forest

variable (p : Pending)

abbrev delayed : Instance :=
  { p.e.read with M := Delay.charge p.parent p.e.dimension, hM := Nat.succ_pos _ }

abbrev Frame := GI.Auxiliary.SingleExponential.Recursion.Frame history p.delayed

variable (f : p.Frame) (a b : p.e.Wˣ)
    (ha : p.e.P.allows f.z a) (hb : p.e.R.allows f.z b)

def fresh := p.e.restrict f.K f.localList f.local_top f.z a b ha hb

theorem restore :
    (fun g : f.K => g.val * f.z) '' (p.fresh f a b ha hb).goal = f.solutions :=
  p.e.back _ _ f.local_top _ _ _ ha hb

theorem drop : 8 * (p.fresh f a b ha hb).dimension < p.delayed.M :=
  Delay.fits p.ht p.small

end Pending
end GI.RAM.Auxiliary.SingleExponential.Components
