module

public import GITheory.LogSquared.Classical.Reconstruct

@[expose] public section

/-!
# Reading the lift without choosing a splitting

The proof of splitting supplies no data to the lookup function. The
identity default is unreachable on a complete list.
-/

namespace GI.LogSquared.Classical.Natural
open GI.FiniteAlgebra Submodule

variable {K G J V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group G] [Group J] {Q : ProjectiveRight K J V} {π : G →* J}

theorem aligned_lift [Nontrivial V] (hi : InnerIrreducible Q π)
    {ρ : G →* (V ≃ₗ[K] V)} (ha : ∀ g, Align Q π g (ρ g)) :
    GI.Linear.Irreducible ρ ∧ Lifts Q π ρ := by
  refine ⟨⟨inferInstance,?_⟩,?_⟩
  · intro U hu
    apply hi U
    intro g x hx
    obtain ⟨c,hc⟩ := ha g⁻¹
    have h := hc x
    rw [map_inv,inv_inv] at h
    rw [h]
    exact U.smul_mem _ (hu _ _ hx)
  intro g x
  obtain ⟨a,h⟩ := ha g
  change (K ∙ x).map (Q.act (π g)⁻¹).toLinearMap = _
  rw [Submodule.map_span,Set.image_singleton]
  exact (Submodule.span_singleton_eq_span_singleton.mpr ⟨a,(h x).symm⟩).symm

variable [DecidableEq G]

def entry (t : List (G × (V ≃ₗ[K] V))) (g : G) : V ≃ₗ[K] V :=
  ((t.find? (fun z => decide (z.1 = g))).map Prod.snd).getD 1

theorem entry_eq {t : List (G × (V ≃ₗ[K] V))} {ρ : G →* (V ≃ₗ[K] V)}
    (ht : ∀ g B, (g,B) ∈ t ↔ B = ρ g) (g : G) : entry t g = ρ g := by
  unfold entry
  cases he : t.find? (fun z => decide (z.1 = g)) with
  | none =>
    exact (List.find?_eq_none.mp he (g,ρ g) ((ht g _).mpr rfl) (decide_eq_true rfl)).elim
  | some z =>
    have hz := List.find?_some he
    have h : z.1 = g := of_decide_eq_true hz
    exact ((ht z.1 z.2).mp (List.mem_of_find?_eq_some he)).trans (congrArg ρ h)

variable [Fintype G] [Group.IsPerfect G] (hs : Splits Q π)
    {s : List G} (hall : ∀ g, g ∈ s)

def reader (hs : Splits Q π) (hall : ∀ g, g ∈ s) : G →* (V ≃ₗ[K] V) :=
  MonoidHom.mk' (entry (reconstruct Q π s)) (by
    obtain ⟨ρ,_,ht,_⟩ := reconstruct_spec Q π hs s hall
    intro a b
    simp only [entry_eq ht,map_mul])

theorem reader_spec (g : G) : Align Q π g (reader hs hall g) := by
  obtain ⟨ρ,ha,ht,_⟩ := reconstruct_spec Q π hs s hall
  change Align Q π g (entry (reconstruct Q π s) g)
  rw [entry_eq ht]
  exact ha g

end GI.LogSquared.Classical.Natural

