module

public import GIReduce.Bound.LogSquared.Stages.Return
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Ordinary

@[expose] public section

/-!
# An ordinary child of a preliminary intersection on the same mixed path
-/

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
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G) (z : Test H)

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
    {guard gate : Prop}
    (full : guard → gate → listGroup C.relations ≤ listGroup z.right.generators)


def ordinaryPart (a fee : ℕ) :
    Fragment go (Tables.Answer H) (fun ans => gate → z.Correct ans) guard
      (GI.CFSG.Scale.ledger * total v) 0 (Track.returnCost j k a + fee) 1 := by
  let bound := h.account B hb hg z L data hw rfl moves equiv main.factors main.outer_estimates
    adm pos (A := Track.weight d k)
  let p := Return.descend main (h.job_compact B hb hg z) r go reach hl
    (h.frame_exact B hb hg z L data) bound.2 hd a
  let D := p.finish (done := fun ans => guard → gate → z.Correct ans)
    (Cut.recover C.relations z) fee
    (fun b h₁ h₂ h₃ => h.job_good B hb hg z (full h₂ h₃) _ h₁)
  let J := D.adapt (guard' := guard) (fun _ => trivial) bound.1 le_rfl
  exact { J with valid := fun f hg hf hr => J.valid f hg hf hr hg }

end GI.LogSquared.Wide.Stages
end
