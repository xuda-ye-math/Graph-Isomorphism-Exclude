module

public import GIReduce.Bound.LogSquared.Chief.Affine

@[expose] public section

/-!
# The four comparisons on the packed cover

For a single position the fixed-domain splitter has constant spread.
Only the nonsolvable elementary case needs general affine transport.
The diagonal on a perfect section uses a polynomial degree action.
-/

set_option autoImplicit false
namespace GI.LogSquared.Chief
open GI.Faithful GI.Faithful.Layer
open GI.LogSquaredBudget (domain coefficient sum product power)
variable {d j k N a b c e : ℕ} {t : TopQuestion d} {B U : Slice t.J}
open GI.Faithful.Inflated
variable {l r : ℕ}

structure SmallAction (d j k l : ℕ) where
  build {N : ℕ} {x : TopQuestion d} (h : SmallIndex j N x) (he : x.J.cyclicLifts = [])
    {L H : Slice x.J} (w : PerfectStep L H) :
    {R : w.Action l // R.n ≤ Listed.limit d N k}

structure Access (d j k l a b : ℕ) where
  block : Cyclic.Block
  action : SmallAction d j k l
  affine : Transport d j
  priced : Tariff affine a b

variable (S : Access d j k l a b) (h : SmallIndex j N t) (he : t.J.cyclicLifts = [])
    (hb : t.J.cover.denominator ≤ B.group) (hu : B.group ≤ U.group)
    (m : Mode (Listed.limit d N k) B U) (z : t.AtSlice U)

def step : t.AtSlice B :=
  match m with
  | .basic (.listed _) => TopQuestion.AtSlice.step B hu z
  | .basic (.linear hs v) => linear hu z (t.leaves B U hs v)
  | .vector _v _ _ => linear hu z (Chief.leaves h he hb S.affine S.priced)
  | .chief w _ => compare S.block (S.action.build h he w).val z N

theorem step_length {x} (hx : (step S h he hb hu m z).data.answer = some x) :
    x.generators.length ≤ t.measure^108 := by
  cases m with
  | basic m =>
    cases m with
    | listed => exact (TopQuestion.AtSlice.step_length B hu z hx).trans t.step_cap
    | linear hs v => exact linear_length hu z (t.leaves B U hs v) hx
  | vector v _ _ => exact linear_length hu z (Chief.leaves h he hb S.affine S.priced) hx
  | chief w _ => exact compare_length S.block (S.action.build h he w).val z hx

end GI.LogSquared.Chief
