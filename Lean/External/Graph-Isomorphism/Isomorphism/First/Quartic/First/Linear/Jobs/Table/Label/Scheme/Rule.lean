module

public import GIMachine.First.Quartic.LabelScheme.Equations
public import GIReduce.Table.Label.ActiveOrbit

@[expose] public section

/-!
# The local decision used by all four label plans

A mixed layer bisects exactly the active sets of size at most u. In a
pure layer a threshold of zero or n implements the corresponding
constant choice. Each descent stays within the original active set.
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

def threshold : ℕ :=
  match mode with
  | .standard (.listed _) => 0
  | .standard (.natural _) => n
  | .letters _ _ => n
  | .mixed _ => u

def exponent : ℕ :=
  match mode with
  | .standard (.listed _) => u
  | _ => 3 * u

def atCluster (S : Scope R H) (h : Limits P s d W) (hu : 2 ^ u ≤ W) :
    LocalOn P A d W (exponent mode) :=
  match mode with
  | .standard (.listed ho) => fun y hy _ => Label.Input.localListed S P h hu ho y hy
  | .standard (.natural hp) => fun y hy _ => Label.Input.localPoints S P h hu hp y hy
  | .letters _ ht => Active.localLetters S P h hu ht
  | .mixed hm => Mixed.localPlan S hm h hu

theorem small (hc : 1 ≤ C.card) (hs : C ⊆ A) (hr : (C.image P.parent).card ≤ 1)
    (h : C.card ≤ threshold mode) : C.card ≤ u := by
  obtain ⟨j,hj⟩ := inside_one P hc hr
  cases mode with
  | standard b =>
    cases b with
    | listed _ =>
      change C.card ≤ 0 at h
      omega
    | natural hp => exact (subset_cluster P hj).trans (hp j)
  | letters _ ht =>
    exact (Finset.card_le_card (show C ⊆ A.filter (fun x => P.parent x = j) from
      fun x hx => Finset.mem_filter.mpr ⟨hs hx,hj x hx⟩)).trans (ht j)
  | mixed _ => exact h

theorem cap (z : Label.Input ρ C M K T) (hc : 1 ≤ C.card) (hs : C ⊆ A)
    (hr : (C.image P.parent).card ≤ 1) (h : ¬C.card ≤ threshold mode) :
    Capped z.actors (tuple ρ C) Subtype.val (2 ^ u) := by
  obtain ⟨j,hj⟩ := inside_one P hc hr
  apply z.domain.stable.tuple_cap P z.actors hc hj
  have hn : C.card ≤ n := (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  cases mode with
  | standard b =>
    cases b with
    | listed ho => exact ho j
    | natural _ => exact False.elim (h hn)
  | letters _ _ => exact False.elim (h hn)
  | mixed hm =>
    apply (hm j).resolve_right
    rintro ⟨_,ht⟩
    exact h ((Finset.card_le_card (show C ⊆ A.filter (fun x => P.parent x = j) from
      fun x hx => Finset.mem_filter.mpr ⟨hs hx,hj x hx⟩)).trans ht)

end Rule

end GI.Quartic.TableRAM.Primitive.Labelled.Plan

