module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Scheme.Rule

@[expose] public section

/-!
# Profile equations for a single occupied cluster

Only the plan bytes survive enlargement of a budget. In the mixed
case the semantic algorithm performs a size test, whereas in the
other three cases the threshold implements a constant decision.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Plan

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Tables GI.Tables.Label GI.Tables.Fixed
open GI.Faithful (Numbered)
open GI.RAM.First.Labels

namespace Rule

variable {G H : Type} [Group G] [Group H] {s d n m W u : ℕ}
    {R : Numbered d s G} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {P : Layer ρ σ} {A C : Finset (Fin n)} {M K T : Subgroup H}
    (mode : Active P A d u)

variable (S : Scope R H) (h : Limits P s d W) (hu : 2 ^ u ≤ W)
    (z : Label.Input ρ C M K T) (hc : 1 ≤ C.card) (hs : C ⊆ A)
    (hr : (C.image P.parent).card ≤ 1)

theorem points (ht : C.card ≤ threshold mode) :
    (atCluster mode S h hu z hc hs hr).plan =
      (z.points S P h hc
        ((Nat.pow_le_pow_right (by decide) (small mode hc hs hr ht)).trans hu)).plan := by
  cases mode with
  | standard b =>
    cases b with
    | listed _ =>
      change C.card ≤ 0 at ht
      omega
    | natural _ => rfl
  | letters _ _ => rfl
  | mixed hm =>
    change C.card ≤ u at ht
    dsimp only [atCluster,Mixed.localPlan]
    rw [dite_eq_left ht]
    rfl

theorem listed (ht : ¬C.card ≤ threshold mode) (ha : 2 ≤ C.card) :
    let hv := cap mode z hc hs hr ht
    let e := z.refinement S hv
    let y := z.stabilize S hv (by rw [tuple_fixed]; exact inf_le_right)
    profile S.base (atCluster mode S h hu z hc hs hr).plan =
      (if 2 ≤ e.reps.length then Codec.nat.put 2 ++ frame (Restriction.refineData S.base e)
        else []) ++ profile S.base (y.fixed S P h hc (by rw [tuple_fixed]; exact inf_le_right)).plan := by
  have hn : C.card ≤ n := (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  cases mode with
  | standard b =>
    cases b with
    | listed _ =>
      dsimp only [atCluster,Label.Input.localListed]
      rw [dite_eq_right (by omega : ¬C.card = 1)]
      dsimp only [Label.Input.step]
      erw [LabelScheme.refined]
    | natural _ => exact False.elim (ht hn)
  | letters _ _ => exact False.elim (ht hn)
  | mixed hm =>
    change ¬C.card ≤ u at ht
    dsimp only [atCluster,Mixed.localPlan]
    rw [dite_eq_right ht]
    dsimp only [Label.Input.step]
    erw [LabelScheme.refined]

theorem single (ha : C.card = 1) :
    profile S.base (atCluster mode S h hu z hc hs hr).plan =
      pointWord (Subset.Domain.single C ha).val := by
  by_cases ht : C.card ≤ threshold mode
  · rw [points _ _ _ _ _ _ _ _ ht,Label.Input.points,dite_eq_left ha]
    rfl
  have hn : C.card ≤ n := (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  cases mode with
  | standard b =>
    cases b with
    | listed _ =>
      dsimp only [atCluster,Label.Input.localListed]
      rw [dite_eq_left ha]
      rfl
    | natural _ => exact False.elim (ht hn)
  | letters _ _ => exact False.elim (ht hn)
  | mixed hm =>
    have hv := cap (.mixed hm) z hc hs hr ht
    change ¬C.card ≤ u at ht
    have he : ¬2 ≤ (z.refinement S hv).reps.length := by
      have hl : (z.refinement S hv).reps.length ≤ 2 ^ u := hv.length
      have : 2 ^ u = 1 := by rw [show u = 0 by omega,pow_zero]
      omega
    dsimp only [atCluster,Mixed.localPlan]
    rw [dite_eq_right ht]
    dsimp only [Label.Input.step]
    erw [LabelScheme.refined,ite_eq_right he]
    rw [Label.Input.fixed,dite_eq_left ha]
    rfl

end Rule

end GI.Quartic.TableRAM.Primitive.Labelled.Plan

