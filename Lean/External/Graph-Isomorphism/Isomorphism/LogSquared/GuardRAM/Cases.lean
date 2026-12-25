module

public import GIReduce.Bound.LogSquared.Synchronized.Cases
public import Isomorphism.LogSquared.GuardRAM.Single
public import Isomorphism.LogSquared.GuardRAM.Selected

@[expose] public section

/-! # Erased, selected and cheap synchronized charts -/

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
    (z : Test H) (L : C.Layout) (action : C.view.ρ.toPerm = H.subtype) (degree : t ≤ n) (linked : L.Linked h)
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
    {gate : Prop}


variable {work calls : ℕ} (a fee : ℕ)
    (budget : returnCost j k a + fee + fee ≤ work) (one : 1 ≤ calls)
    (full : gate → listGroup C.invisible ≤ listGroup z.right.generators)
    (hm : (Track.family R k X).mass node = total v)
    (finish : Tables.Answer H → (Track.family R k X).Reply node)
    (sound : gate → ∀ b, z.Correct b → (Track.family R k X).Good node (finish b))


    (start : (∀ i, Nontrivial (K i)) → C.selected = true → Start C z gate go work calls)

set_option maxHeartbeats 940000 in
theorem only_cases (f : Inputs R c l u) (mask : L.Masked) (empty : C.EmptyClip) :
    Stages.Only X node ((casesOfChart h B hb hg z L action degree linked hw moves equiv
      main adm pos go r hd reach hl a fee budget one full hm finish sound start).visits f) := by
  have hk : ((Track.family R k X).label node).kind = .preliminary := by rw [hl]; rfl
  unfold casesOfChart
  split
  · rename_i blank
    have small := h.blank_iff.mp blank
    have bound := h.trivialAccount B hb hg z action degree small (v := v) (w := w)
      (A := Track.weight d k)
    exact only_single (h.erased small) B hb hg z C.erasedLayout (h.erasedGeometry small action degree)
      main go r hd reach hl hk a fee budget one full hm finish sound
      (bound.1.le.trans (Nat.zero_le _)) bound.2 f (.inr bound.1)
  rename_i blank
  have rows := h.present blank equiv
  have data : h.plain_cut.Geometry L := ⟨action,degree,linked,rows⟩
  split
  · rename_i hs
    exact only_selected h B hb hg z L data hw moves equiv main adm pos go r hd reach hl hs
      a fee budget one full hm finish sound (start rows hs) f mask empty
  rename_i hs
  have bound := h.cheapAccount B hb hg z L data hw (h.inexpensive main.factors adm hs)
    (A := Track.weight d k)
  exact only_single h B hb hg z L data main go r hd reach hl hk a fee budget one full hm finish sound
    bound.1 bound.2 f (.inl mask)

end GI.LogSquared.Wide.Synchronized
end
