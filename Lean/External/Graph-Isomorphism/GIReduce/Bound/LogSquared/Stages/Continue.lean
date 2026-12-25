module

public import GIReduce.Bound.LogSquared.Stages.Pairing

@[expose] public section

/-!
# The two recursive returns on a preliminary chart

Both ordinary calls use the original path. The second one uses a
doubled domain and is needed only on a selected chart. The first
reply is compressed on every trace, including invalid replies.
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

def centerPart (p : GeneratorCoset (H × H)) :
    Fragment go (Tables.Answer (H × H)) (C.gated q gate (.centers p)) True
      (GI.CFSG.Scale.ledger * total v) 0 (Track.returnCost j k a + fee + fee) 1 := by
  by_cases hs : C.selected = true
  · letI := h.toValid.selectedRows_characteristic hs equiv
    exact pairing h B hb hg p L data hw moves h.toValid.selectedRows
      (h.toValid.selectedRows_accepted hs equiv) hs main adm go r hd reach hl a fee
  refine Fragment.terminal go (.done (some p)) ?_
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  intro _ _ _ _ ha
  change Stage.Aligned q (C.denotedCenter q) p at ha
  rw [denotedCenter,ite_eq_right hs] at ha
  exact (Set.inter_eq_self_of_subset_left
    (show p.solutions ⊆ (equalPairs q q : Set (H × H)) from
      fun x hx => mul_inv_eq_one.mp (Subgroup.mem_bot.mp (ha x hx)))).symm

variable (s : Request H) (M : Lifts C.top s.left) (full : gate → s.Full q)
    {work calls : ℕ} (budget : Track.returnCost j k a + fee + fee ≤ work) (one : 1 ≤ calls)

def continueChart (start : FirstStep C q gate go work calls (C.firstTest s M)) :
    handlers C s M q gate go (total v) work calls := by
  refine assemble C s M q gate go (total v) work calls (C.firstTest s M)
    h.toValid full (C.first_occurs s M) start ?_ ?_
  · intro z
    let child := ordinaryPart h B hb hg z L data hw moves equiv main adm pos go r hd reach hl
      (guard := C.stageGuard gate (C.firstTest s M) (.ordinary z)) (gate := gate)
      (fun hx => hx) a fee
    exact (child.finish (done := C.gated q gate (.ordinary z)) C.packed fee
      (fun y hy hh => (C.packed_exact y).trans (hy hh))).price budget one
  · intro p
    exact (centerPart h B hb hg L data hw moves equiv main adm go r hd reach hl
      (gate := gate) a fee p).price budget one

end GI.LogSquared.Wide.Stages
end
