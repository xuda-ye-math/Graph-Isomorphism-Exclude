module

public import Isomorphism.First.Alternative.Labels.Admissible

@[expose] public section

/-!
# Joining an ordered pair

The new pair is inserted into the current table and all invariant
consequences are computed. A failed admissibility test returns the
old table unchanged.
-/

noncomputable section

namespace GI.RAM.FrameTable.Labels

open Formula GI.Service

def seed {d : ℕ} {x : Faithful.Input d} (Q : Partition x.domain) (i j : Fin x.degree) :=
  insert (i,j) (Finset.univ.filter fun p : Fin x.degree × Fin x.degree => Q.r p.1 p.2)

theorem seed_iff {d : ℕ} {x : Faithful.Input d} (Q : Partition x.domain) (i j u v : Fin x.degree) :
    (u,v) ∈ seed Q i j ↔ (u = i ∧ v = j) ∨ Q.r u v := by
  rw [seed,Finset.mem_insert,Prod.mk.injEq,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

variable {α : Type} {Γ : Context α} {d : α → ℕ} {x : ∀ a, Faithful.Input (d a)}
    {P Q : ∀ a, Partition (x a).domain} {i j : ∀ a, Fin (x a).degree}

theorem seed_grid (h : Source Γ x) (hq : Grid Γ (fun a => (Q a).r.r))
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Grid Γ (fun a => related (seed (Q a) (i a) (j a))) := by
  apply Grid.build h.degree
  intro β Δ e inc u v hu hv
  have same := (Check.finEq hu (hi.weaken inc)).both (Check.finEq hv (hj.weaken inc))
  have was := (hq.weaken inc).read (h.degree.weaken inc) hu hv
  exact (same.either was).congr (fun z => (seed_iff (Q (e z)) _ _ _ _).symm)

theorem extend_grid (h : Source Γ x) (hq : Grid Γ (fun a => (Q a).r.r))
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Grid Γ (fun a => (Partition.extend (x a).cover.generators (x a).cover.generated
      (Q a) (i a,j a)).r.r) :=
  close_grid h (R := fun a => seed (Q a) (i a) (j a)) (seed_grid h hq hi hj)

theorem join_grid (h : Source Γ x)
    (hp : Grid Γ (fun a => (P a).r.r)) (hq : Grid Γ (fun a => (Q a).r.r))
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Grid Γ (fun a => ((P a).joinPair (x a).cover.generators (x a).cover.generated
      (Q a) (i a,j a)).r.r) := by
  let T := fun a => Partition.extend (x a).cover.generators (x a).cover.generated
    (Q a) (i a,j a)
  have ht : Grid Γ (fun a => (T a).r.r) := extend_grid h hq hi hj
  have ha := admissible_check (P := P) (Q := T) h hp ht
  apply (ha.choose ht.word hq.word).congr
  intro a
  change (if (P a).Admissible (T a).r then table (T a).r.r else table (Q a).r.r) =
    table (if (P a).Admissible (T a).r then T a else Q a).r.r
  exact (apply_ite (fun u : Partition (x a).domain => table u.r.r) _ _ _).symm

theorem discrete_grid (h : Source Γ x) :
    Grid Γ (fun a => (Partition.discrete (x a).domain).r.r) := by
  apply Grid.build h.degree
  intro β Δ e inc u v hu hv
  exact Check.finEq hu hv

end GI.RAM.FrameTable.Labels
