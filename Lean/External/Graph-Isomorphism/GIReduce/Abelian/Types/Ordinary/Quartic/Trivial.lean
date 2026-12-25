module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import GIReduce.Abelian.Types.Ordinary.Quartic.Erase

@[expose] public section

/-!
# An ordinary visit with zero row mass

Erasing the slots does not change the top domain. The resulting
ordinary node has zero volume even when its padding slot is large.
The ordinary return then proceeds by the existing terminal test.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart.Valid

open GI.Service GI.Faithful GI.Height GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic

variable {d n t : ℕ} {H : Subgroup (Perm n)} {Q : Subgroup (Perm t)}
    {I G : Type} [Group G] [Fintype I] [DecidableEq I] {C : Chart H Q I n}
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} (h : C.Valid q π e)
    (B : List H) (hb : listGroup B = ⊤) (hg : GammaHat d G)
    (z : Test H) (action : C.view.ρ.toPerm = H.subtype)
    (degree : t ≤ n) (small : ∀ i, Subsingleton (K i))
    [∀ i, Finite (K i)] {w : ℕ} {v : I → ℕ}
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)

universe i

variable {k : ℕ} {j : Internal d} {R : Ordinary.Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} {node : Mixed.Ticket R k ⊕ X.Job}
    (go : Mixed.Respond R T k X node)
    (price : Mixed.Budget T k) (hd : 5 ≤ d)
    (reach : Mixed.Reached R k (state K v Q w n t))
    (hl : (Mixed.family R k X).label node = (state K v Q w n t).label)
    {gate : Prop}
    (full : gate → listGroup C.invisible ≤ listGroup z.right.generators)

omit [DecidableEq I] in
theorem trivialAccount {A : ℕ} :
    let F := (h.erased small).plain_cut.frame B hb hg z C.erasedLayout
      (h.erasedGeometry small action degree)
    F.taskMass = 0 ∧ Mixed.Edge d A (state K v Q w n t) (Mixed.ordinary F) := by
  let D := (h.erased small).plain_cut
  let data := h.erasedGeometry small action degree
  let F := D.frame B hb hg z C.erasedLayout data
  let φ := D.plain B hb (h.erased small).denominator
  have hm : F.taskMass = 0 := by
    unfold F
    rw [D.mass_eq B hb hg z C.erasedLayout data φ]
    simp [total]
  have hp := (D.potential_le B hb hg z C.erasedLayout data φ).trans
    (peak_le _ (peak_nonneg K) (fun i => nomatch i))
  have hl := (D.log_le B hb hg z C.erasedLayout data φ).trans
    (show localBits (fun _ : Empty => Unit) ≤ localBits K from
      Finset.sup_le (fun i => nomatch i))
  refine ⟨hm,Mixed.Edge.expansion (conversion K rfl F.potential_nonneg hp)
    (by intro hh; cases hh) hl (D.frame_order B hb hg z C.erasedLayout data) ?_⟩
  let x := state K v Q w n t
  have hd : (Mixed.ordinary F).topDomain ≤ x.weight A := x.domain_le A
  refine ⟨hm.le.trans (Nat.zero_le _),hd.trans (Nat.le_mul_of_pos_left _ (by decide)),.inl ?_,
    .inl (Nat.le_mul_of_pos_left n
      ((by decide : 0 < 2^49).trans_le GI.CFSG.Scale.massGrowth_ge))⟩
  change F.slotWidth * F.taskMass ≤ _
  rw [hm,mul_zero]
  exact Nat.zero_le _

def trivialPacked : Cut.Packed C q z gate True go (GI.CFSG.Scale.ledger * total v) :=
  let bound := h.trivialAccount B hb hg z action degree small (v := v) (w := w)
    (A := Mixed.factor d k)
  Cut.Packed.wrap hd ((h.erased small).plain_cut.dispatch B hb hg z C.erasedLayout
    (h.erasedGeometry small action degree) go models est price hd reach hl
    (bound.1.le.trans (Nat.zero_le _)) bound.2 (fun _ => full))

end GI.Abelian.Preliminary.Cover.Chart.Valid
