module

public import GITheory.Group.Services.Search.Pair

@[expose] public section

/-!
# Testing for regular normal subgroups

A successful test gives generators for a minimal normal subgroup. A
negative answer certifies the strict lower bound needed by the stabilizer
recursion, even if there are several minimal normal subgroups a priori.
-/

namespace GI.Service.Domain

open Subgroup

variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (x y : X)

def probe := (D.centralList s x y).find? fun g =>
  decide (g ≠ 1 ∧ D.order (D.normal s [g]) ≤ Fintype.card X)

variable (hs : listGroup s = ⊤) (hp : D.ρ.Primitive)

include hs

theorem normal_singleton (g : G) : listGroup (D.normal s [g]) = normalClosure {g} := by
  rw [D.normal_eq hs]
  simp

include hp

theorem probe_some {g : G} (h : D.probe s x y = some g) :
    MinimalNormal (normalClosure {g}) := by
  have hg := List.find?_some h
  rw [decide_eq_true_eq] at hg
  rw [D.order_eq,D.normal_singleton s hs,← Nat.card_eq_fintype_card] at hg
  have : Finite G := Finite.of_injective _ D.faithful
  refine minimal_of_small hp D.faithful (fun he => hg.1 ?_) hg.2
  have hm : g ∈ normalClosure {g} := subset_normalClosure (Set.mem_singleton _)
  exact mem_bot.mp (he ▸ hm)

theorem probe_none (hxy : x ≠ y) (h : D.probe s x y = none) : Dense D.ρ := by
  have : Finite G := Finite.of_injective _ D.faithful
  by_contra hn
  obtain ⟨g,hg,he,hl⟩ := regular_candidate hp D.faithful hn x y hxy
  apply List.find?_eq_none.mp h g ((D.centralList_iff s x y hs hp g).mpr hg)
  apply decide_eq_true
  rw [D.order_eq,D.normal_singleton s hs,← Nat.card_eq_fintype_card]
  exact ⟨he,hl⟩

end GI.Service.Domain
