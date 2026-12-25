module

public import Isomorphism.LogSquared.GuardRAM.Center

@[expose] public section

/-! # A matching stage carries no recursive mass -/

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

variable (s : Request H) (M : Lifts C.top s.left) (full : gate → s.Full q)
    {work calls : ℕ} (budget : Track.returnCost j k a + fee + fee ≤ work) (one : 1 ≤ calls)


theorem no_matching {Y : Type} {good : Y → Prop} {guard : Prop}
    (D : Fragment go Y good guard 0 0 work calls) (hg : guard) (f : Inputs R c l u) :
    D.visits f = [] := by
  let J := Track.family R k X
  have bound : ((D.visits f).map (fun i => J.mass (J.next node i)^4)).sum ≤ 0 := by
    simpa using D.fourth f hg
  by_contra hn
  apply (not_lt_of_ge bound)
  apply List.sum_pos
  · intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact pow_pos (lt_of_lt_of_le zero_lt_one (J.positive _)) _
  · simpa using hn

theorem only_handlers (start : FirstStep C q gate go work calls (C.firstTest s M))
    (f : Inputs R c l u) (mask : L.Masked) :
    Only X node ((continueChart h B hb hg L data hw moves equiv main adm pos
      go r hd reach hl a fee s M full budget one start).visits f) := by
  let T := continueChart h B hb hg L data hw moves equiv main adm pos
    go r hd reach hl a fee s M full budget one start
  intro y hy
  obtain ⟨i,hi,hy⟩ := List.mem_flatMap.mp hy
  cases i with
  | matching z =>
    have h₀ := no_matching go (T.piece (.matching z)) (T.inside f _ hi) f
    change y ∈ (T.piece (.matching z)).visits f at hy
    rw [h₀] at hy
    exact False.elim (List.not_mem_nil hy)
  | ordinary z =>
    exact only_plain h B hb hg z L data hw moves equiv main adm pos
      go r hd reach hl (guard := C.stageGuard gate (C.firstTest s M) (.ordinary z))
      (gate := gate) (fun hx => hx) a fee f mask _ hy
  | centers p =>
    exact only_center h B hb hg L data hw moves equiv main adm go r hd reach hl
      (gate := gate) a fee p f mask _ hy

end GI.LogSquared.Wide.Stages
end
