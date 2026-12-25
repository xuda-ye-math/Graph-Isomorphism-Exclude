module

public import GITheory.FPT.Classification
public import GITheory.FPT.Ledger
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Ordinary

@[expose] public section

/-!
# A direct ordinary visit when row costs are already bounded

This construction needs neither an irreducibility promise on the
row groups nor a selection test. The child keeps the original
denominator and therefore the exact original row costs.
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
    (z : Test H) (L : C.Layout) (data : h.plain_cut.Geometry L)
    [∀ i, Finite (K i)] {w : ℕ} (hw : L.Bounded w t)
    {v : I → ℕ} (cheap : Cheap K v)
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

include hw cheap in
theorem cheapAccount {A : ℕ} :
    let F := h.plain_cut.frame B hb hg z L data
    F.taskMass ≤ GI.CFSG.Scale.ledger * total v ∧
      Mixed.Edge d A (state K v Q w n t) (Mixed.ordinary F) := by
  let F := h.plain_cut.frame B hb hg z L data
  let φ := h.plain_cut.plain B hb h.denominator
  have hm := (h.plain_cut.mass_eq B hb hg z L data φ).le.trans cheap
  exact ⟨hm,Mixed.Edge.expansion
    (conversion K rfl F.potential_nonneg (h.plain_cut.potential_le B hb hg z L data φ))
    (by intro hh; cases hh) (h.plain_cut.log_le B hb hg z L data φ)
    (h.plain_cut.frame_order B hb hg z L data) (h.plain_cut.growth B hb hg z L data hw hm)⟩

def cheapPacked : Cut.Packed C q z gate True go (GI.CFSG.Scale.ledger * total v) :=
  let bound := h.cheapAccount B hb hg z L data hw cheap (A := Mixed.factor d k)
  Cut.Packed.wrap hd (h.plain_cut.dispatch B hb hg z L data go models est price hd reach hl
    bound.1 bound.2 (fun _ => full))

end GI.Abelian.Preliminary.Cover.Chart.Valid
