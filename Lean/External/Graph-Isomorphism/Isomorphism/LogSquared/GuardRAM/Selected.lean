module

public import GIReduce.Bound.LogSquared.Synchronized.Selected
public import Isomorphism.LogSquared.GuardRAM.Double

@[expose] public section

/-! # Matching, ordinary and center stages on a selected chart -/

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
    (full : gate → listGroup C.invisible ≤ listGroup z.right.generators)
    (hm : (Track.family R k X).mass node = total v)
    (finish : Tables.Answer H → (Track.family R k X).Reply node)
    (sound : gate → ∀ b, z.Correct b → (Track.family R k X).Good node (finish b))

theorem only_selected (start : Start C z gate go work calls)
    (f : Inputs R c l u) (mask : L.Masked) (empty : C.EmptyClip) :
    Stages.Only X node ((selected h B hb hg z L data hw moves equiv main adm pos go r hd reach hl hs
      a fee budget one full hm finish sound start).visits f) := by
  let D := plan h B hb hg z L data hw moves equiv main adm pos go r hd reach hl hs
    a fee budget one start
  intro y hy
  obtain ⟨i,hi,hy⟩ := List.mem_flatMap.mp hy
  cases i with
  | matching t =>
    change y ∈ (D.piece (.matching t)).visits f at hy
    have hz := Stages.no_matching go (D.piece (.matching t)) (D.inside f _ hi) f
    rw [hz] at hy
    exact False.elim (List.not_mem_nil hy)
  | ordinary t =>
    exact only_double h B hb hg t L data hw moves equiv main adm pos go r hd reach hl hs
      (gate := gate) a fee f mask empty _ hy
  | centers p =>
    have geo : (h.cut moves equiv).Geometry L :=
      ⟨data.action,data.degree,data.linked,data.rows⟩
    exact Stages.only_center (h.cut moves equiv) B hb hg L geo hw moves equiv main adm go
      r hd reach hl (gate := gate) a fee p f mask _ hy

end GI.LogSquared.Wide.Synchronized
end
