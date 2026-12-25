module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralCenters.Script
public import GIReduce.Bound.LogSquared.Synchronized.Paired

@[expose] public section

/-!
# Comparison and the two returns on one three-stage schedule
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Synchronized
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Match
open GI.Abelian.Preliminary.Match.Motion GI.FiniteAlgebra.Transport Track Focused
universe v z
open GI.Service GI.Height Subgroup GI.Abelian.Preliminary.GeneralCenters
variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Cover.Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (z : Test H) (L : C.Layout) (data : h.plain_cut.Geometry L)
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
    (hs : C.selected = true) {gate : Prop}


variable {work calls : ℕ} (a fee : ℕ)
    (budget : returnCost j k a + fee + fee ≤ work) (one : 1 ≤ calls)

abbrev Start (C : Cover.Chart H Q I n) (z : Test H) (gate : Prop)
    (go : Track.Respond R k X c l u node) (work calls : ℕ) :=
  Fragment go (Tables.Answer H)
    (fun b => gate → (GeneralCenters.first C z).Correct b) True 0 0 work calls

def fixed (D : Start C z gate go work calls) (y : Test H) :
    Fragment go (Tables.Answer H) (fun b => gate → y.Correct b)
      (y = GeneralCenters.first C z) 0 0 work calls where
  body := D.body
  visits := D.visits
  valid f hy hf hr := by
    rw [hy]
    exact D.valid f trivial hf hr
  localCost f _ := D.localCost f trivial
  requests f _ := D.requests f trivial
  fourth f _ := D.fourth f trivial

def plan (D : Start C z gate go work calls) :
    Stages.Plan go (script C B z) (good C q gate) (GI.CFSG.Scale.ledger * total v) work calls := by
  have geo : (h.cut moves equiv).Geometry L :=
    ⟨data.action,data.degree,data.linked,data.rows⟩
  refine ⟨GeneralCenters.guard C q π z,?_,?_⟩
  case refine_2 => exact fun f => GeneralCenters.inside B z h hs equiv hb _
  intro s
  cases s with
  | matching y => exact fixed z go D y
  | ordinary y =>
    exact (pairedReturn h B hb hg y L data hw moves equiv main adm pos go r hd reach hl hs
      (gate := gate) a fee).price budget one
  | centers p =>
    exact (Stages.centerPart (h.cut moves equiv) B hb hg L geo hw moves equiv main adm go
      r hd reach hl (gate := gate) a fee p).price budget one

end GI.LogSquared.Wide.Synchronized
end
