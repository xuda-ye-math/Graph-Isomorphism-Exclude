module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Blank
public import GIReduce.Abelian.Preliminary.Enumeration.GeneralPair.Single
public import GIReduce.Abelian.Preliminary.Enumeration.GeneralPair.Reached
public import GIReduce.Abelian.Preliminary.Enumeration.GeneralCenters.Action
public import GIReduce.Abelian.Types.Ordinary.Enumeration.Cheap

@[expose] public section

/-!
# Preliminary comparison after the top probe

The visible chart chooses among erasing trivial rows, a single ordinary
visit and a comparison followed by two ordinary visits. Every branch
keeps a sixth of both budgets free for the preceding top calculation.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart.Valid

open GI.Service GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
  GI.Faithful.Ordinary.Frame.Enumeration

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (z : Test H) (L : C.Layout)
    (action : C.view.ρ.toPerm = H.subtype) (degree : t ≤ n) (linked : L.Linked h)
    [∀ i, Finite (K i)] {w : ℕ} (hw : L.Bounded w t)
    (moves : Moves π e) (hp : Function.Surjective π)
    (equiv : ∀ i j, Nonempty (K i ≃* K j)) (U : Numbered d t Q)

universe i

variable {k b : ℕ} {hd : 5 ≤ d} {j : Internal d} {R : Frame j} {T : Raised.Plan}
    {r : Rules} (S : Core T hd b) (budget : Bounds T k (lateTable T) r)
    (hlarge : 126 ≤ T.a)
    {v : I → ℕ} (adm : ∀ i, Admissible (K i) (v i)) (pos : 1 ≤ total v)
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node)
    (reach : Mixed.Reached R k (state K v Q w n t))
    (hl : (Mixed.family R k X).label node = (state K v Q w n t).label)
    (hmLocal : total v ≤ 2 * R.maxLog)
    {gate : Prop} (full : gate → listGroup C.invisible ≤ listGroup z.right.generators)
    (normalized : gate → (Match.side q z.left).map π = (Match.side q z.right).map π ∧
      z.left.rep = 1 ∧ π (q z.right.rep) = 1)
    (hm : (Mixed.family R k X).mass node = total v)

def enumerationSelectedAction (rows : ∀ i, Nontrivial (K i)) (hs : C.selected = true) :
    GeneralCenters.Conditional go z gate n (GeneralCenters.reserve (work T j))
      (GeneralCenters.reserve (calls T j)) := by
  have data : h.plain_cut.Geometry L := ⟨action,degree,linked,rows⟩
  have hk : ((Mixed.family R k X).label node).kind = .preliminary := by rw [hl]; rfl
  let start := GeneralPair.enumerationReached C z q gate go h moves hp equiv rows hg U S budget hlarge
    adm reach hmLocal hs normalized
  exact h.enumerationGeneralAction B hb hg z L data hw moves equiv S.models S.estimates adm pos go
    budget.paths hd reach hl hs full start hk hm

def enumerationAllCases :
    GeneralCenters.Conditional go z gate n (GeneralCenters.reserve (work T j))
      (GeneralCenters.reserve (calls T j)) := by
  have hk : ((Mixed.family R k X).label node).kind = .preliminary := by rw [hl]; rfl
  by_cases empty : C.blank = true
  · exact GeneralPair.enumerationSingle (h.enumerationTrivialPacked B hb hg z action degree (h.blank_iff.mp empty)
      S.models S.estimates go budget.paths hd reach hl full) hk hm
  have rows := h.present empty equiv
  by_cases hs : C.selected = true
  · exact h.enumerationSelectedAction B hb hg z L action degree linked hw moves hp equiv U S budget hlarge
      adm pos go reach hl hmLocal full normalized hm rows hs
  have data : h.plain_cut.Geometry L := ⟨action,degree,linked,rows⟩
  exact GeneralPair.enumerationSingle (h.enumerationCheapPacked B hb hg z L data hw (h.inexpensive S.models adm hs)
    S.models S.estimates go budget.paths hd reach hl full) hk hm

end GI.Abelian.Preliminary.Cover.Chart.Valid
