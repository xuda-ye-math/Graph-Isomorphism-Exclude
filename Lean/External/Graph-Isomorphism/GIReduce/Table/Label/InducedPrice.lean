module

public import GIReduce.Table.Label.Induced

@[expose] public section

/-!
# The cost of all row orbits

The original row length bounds both each restricted table and the
number of such tables. The final conjunction and its empty case are
included. All bounds hold for arbitrary replies and compact input cells.
-/

namespace GI.Tables.Label.Orbit

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d n m u k W : ℕ}
    {R : Numbered d s G} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {p : Layer ρ σ} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (τ : RightAction H (Fin k)) (hn : 1 ≤ n) (mode : Policy p u) (hk : ρ.toPerm.ker ≤ τ.toPerm.ker)
    (c : Cells H k) (f : Replies R r t)

theorem all_compact :
    ∀ z ∈ List.ofFn ((all S r t hd τ hn mode hk c).run f), Compact s z := by
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  rw [all,Collect.at_index _ _ _ _ (List.mem_finRange i)]
  exact transitive_compact _ _ _ _ _ _ _ _ _ _ _

variable (hw : basis S r t n k * allowance m u ≤ W) (hc : SmallCells s c)

include hw hc

theorem one_within (i : Fin k) :
    Query.Within (fun q => q.val.measure R) f (one S r t hd τ hn mode hk c i)
      ⟨W ^ 43, W ^ 41, W ^ 26⟩ := by
  have hi : (roster S τ i).points.length ≤ k :=
    (Roster.orbit_size τ S.base.gens S.base.generated i).trans (Fintype.card_fin k).le
  have he := (Nat.mul_le_mul_right _ (basis_mono (n := n) S r t hi)).trans hw
  exact transitive_within S r t hd _ _ hn mode _ he _ f (fun _ _ => hc _ _)

theorem all_within :
    Query.Within (fun q => q.val.measure R) f (all S r t hd τ hn mode hk c)
      ⟨W ^ 44, W ^ 42, W ^ 26⟩ := by
  have he := Collect.within none (one S r t hd τ hn mode hk c) f (List.finRange k)
    (size := fun q => q.val.measure R) (b := ⟨W ^ 43,W ^ 41,W ^ 26⟩)
    (fun i _ => one_within S r t hd τ hn mode hk c f hw hc i)
  rw [List.length_finRange] at he
  have hk := Size.one (count S r t hw)
  exact Charges.raise he (Size.mul hk le_rfl) (Size.mul hk le_rfl) le_rfl

theorem solve_within :
    Query.Within (fun q => q.val.measure R) f (solve S r t hd τ hn mode hk c)
      ⟨W ^ 46, W ^ 43, W ^ 26⟩ := by
  have h := valid_scale S r t hw
  have hl := Size.one (count S r t hw)
  have h₁ := Size.add h.two hl (Size.one h.one)
  have h₂ := Size.add h.two hl (Size.one h.two)
  have hp := Nat.pow_le_pow_left h₁ 3
  rw [← Nat.pow_mul] at hp
  have hu := Size.mul (Size.mul hp h.gens) (Size.one h.operation)
  have hb := S.impose_within r t hd _ f (all_compact S r t hd τ hn mode hk c f)
  rw [List.length_ofFn] at hb
  have hm := Size.plus h.two (Size.mul (Size.mul h₂ h.gens) (Size.one h.operation))
    (Size.mul h₂ (h.fee 15))
  have hw' := Size.plus h.two hu (Size.plus h.two (le_refl (W ^ 44)) hm)
  have hq := Size.plus h.two (le_refl (W ^ 42)) h₁
  apply Charges.raise _ hw' hq le_rfl
  apply Charges.charge
  apply Charges.bind (all_within S r t hd τ hn mode hk c f hw hc)
  exact Charges.raise hb le_rfl le_rfl (Size.up h.two (Nat.pow_le_pow_left h.packet _) (by decide))

end GI.Tables.Label.Orbit
