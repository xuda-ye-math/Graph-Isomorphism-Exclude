module

public import GIReduce.Bound.LogSquared.Stages.Continue
public import Isomorphism.LogSquared.GuardRAM.Paired

@[expose] public section

/-! # A selected center pair is the only possible recursive branch -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Stages
open GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover GI.Abelian.Preliminary.Cover.Chart
open GI.Bound GI.Faithful.Ordinary GI.Tasks
open GI.Service GI.Faithful Subgroup

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Cut q π e C.relations)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)

open GI.Height GI.Faithful.Ordinary.Frame

variable (L : C.Layout)
    (data : h.Geometry L)
    [∀ i, Finite (K i)] {w : ℕ} (hw : L.Bounded w t)
    (moves : Moves π e) (equiv : ∀ i j, Nonempty (K i ≃* K j))
    (main : GI.CFSG)
    {v : I → ℕ} (adm : ∀ i, GI.Abelian.Preliminary.Admissible (K i) (v i)) (pos : 1 ≤ total v)

universe i

variable {k : ℕ} {j : Internal d} {R : Ordinary.Frame j} {c : Rules} {l u : ℕ}
    {X : Tariff.Auxiliary.{i}} {node : Track.Ticket R k ⊕ X.Job}
    (go : Track.Respond R k X c l u node)
    (r : Track.Reserve R k c u) (hd : 5 ≤ d)
    (reach : Track.Reaches R k (state K v Q w n t))
    (hl : (Track.family R k X).label node = (state K v Q w n t).label)
    {gate : Prop} (a fee : ℕ)

theorem only_center (p : GeneratorCoset (H × H)) (f : Inputs R c l u) (mask : L.Masked) :
    Only X node ((centerPart h B hb hg L data hw moves equiv main adm go r hd reach hl
      (gate := gate) a fee p).visits f) := by
  unfold centerPart
  split
  · rename_i hs
    let _ := h.toValid.selectedRows_characteristic hs equiv
    exact only_pair h B hb hg p L data hw moves h.toValid.selectedRows
      (h.toValid.selectedRows_accepted hs equiv) hs main adm go r hd reach hl
      (gate := gate) a fee f mask
  · exact nil_only _ _

end GI.LogSquared.Wide.Stages
end
