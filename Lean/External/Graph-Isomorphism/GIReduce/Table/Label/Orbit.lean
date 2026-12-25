module

public import GIReduce.Table.Label.Solve
public import GITheory.Table.Label.Orbit

@[expose] public section

/-!
# A transitive table induced by a small permutation domain

The source coset subgroup is a row stabilizer, found by Schreier
generators and compression. The common subgroup is the full acting
group. Only the point action's kernel condition is needed. The actual
row representatives come from an orbit traversal.
-/

namespace GI.Tables.Label.Orbit

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d n m u k : ℕ}
    {R : Numbered d s G} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {p : Layer ρ σ} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (τ : RightAction H (Fin k)) (i : Fin k)

def stabilizer : Name (τ.stabilizer i) :=
  (Name.mk (Sift.stabilizerList τ i S.base.gens) (by
    rw [Sift.stabilizerList_correct,S.base.generated,inf_of_le_right le_top])).shorten S

theorem stabilizer_length : (stabilizer S τ i).gens.length ≤ s ^ 2 :=
  Name.shorten_length _ _

variable (hn : 1 ≤ n) (mode : Policy p u) (hk : ρ.toPerm.ker ≤ τ.toPerm.ker)

def problem : Input ρ Finset.univ (τ.stabilizer i) ⊤ ⊤ :=
  ⟨domain_univ ρ (kernel τ i ρ hk),stabilizer S τ i,⟨S.base.gens,S.base.generated⟩⟩

include hn in
theorem active : 1 ≤ (Finset.univ : Finset (Fin n)).card := by
  simpa only [Finset.card_univ,Fintype.card_fin] using hn

def rows := side τ S.base.gens i

variable (c : Cells H k)

def rowSetup (s k : ℕ) := (k + 1) ^ 2 * (s ^ 2 + 1)

def transitive : Cmd R r t (Answer H) :=
  .charge (rowSetup s k * t.measure R ^ r.operation)
    ((problem S τ i hk).solve S r t (rows S τ i) (rows S τ i) mode (active hn) hd c)

variable (f : Replies R r t)

theorem transitive_exact (ht : ∀ j, ∃ g, τ.act i g = j) (hc : Compatible τ (entries c))
    (hv : Valid f (transitive S r t hd τ i hn mode hk c)) :
    Exact ((transitive S r t hd τ i hn mode hk c).run f) (Matches τ (entries c)) := by
  rw [← match_eq τ S.base.gens i _ hc]
  have he := distinct τ _ i S.base.generated ht
  exact (problem S τ i hk).solve_exact S r t _ _ mode (active hn) hd c f
    ⟨he,he,common _ _ _,common _ _ _,hc.ternary,moves τ _ i S.base.generated ht _ hc⟩ hv

theorem transitive_compact : Compact s ((transitive S r t hd τ i hn mode hk c).run f) :=
  (problem S τ i hk).solve_compact S r t _ _ mode (active hn) hd c f

end GI.Tables.Label.Orbit
