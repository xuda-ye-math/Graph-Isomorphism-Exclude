module

public import GIMachine.First.Affine.Chart.Seed.Stages
public import GITheory.Table.BoundedSchreier

@[expose] public section

/-!
# Exact order of a successful capped orbit

Every stage is a prefix of the next. When the capped search stops
because the next list is no longer growing, all remaining padded
stages agree with the ordered answer to the search.
-/

namespace GI.Tables.Bounded

open GI.Sift

variable {G X : Type*} [Group G] [DecidableEq X] (ρ : RightAction G X) (x : X)

theorem prune_prefix (s t : List G) (h : (s.map (ρ.act x)).Nodup) :
    ∃ l, prune ρ x (s ++ t) = s ++ l := by
  induction s with
  | nil => exact ⟨_,rfl⟩
  | cons g s ih =>
    rw [List.map_cons,List.nodup_cons] at h
    obtain ⟨l,hl⟩ := ih h.2
    have hf : s.filter (fun u => decide (ρ.act x u ≠ ρ.act x g)) = s := by
      apply List.filter_eq_self.mpr
      intro u hu
      exact decide_eq_true fun e => h.1 (List.mem_map.mpr ⟨u,hu,e⟩)
    rw [List.cons_append,prune,hl,List.filter_append,hf]
    exact ⟨_,rfl⟩

theorem expanded_eq (s t : List G) (h : (t.map (ρ.act x)).Nodup)
    (hl : (expandOnce ρ x s t).length ≤ t.length) :
    expandOnce ρ x s t = t := by
  obtain ⟨l,he⟩ := prune_prefix ρ x t (t.flatMap fun g => (letters s).map (g * ·)) h
  change expandOnce ρ x s t = t ++ l at he
  rw [he,List.length_append] at hl
  have hz := List.eq_nil_of_length_eq_zero (show l.length = 0 by omega)
  rw [he,hz,List.append_nil]

theorem padded (s : List G) (n : ℕ)
    (h : stages ρ x s (n+1) = stages ρ x s n) (k : ℕ) :
    stages ρ x s (n+k) = stages ρ x s n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,stages,ih]
    exact h

variable {ρ x} {s R : List G} {cap fuel n : ℕ}

theorem search_padded (h : search ρ x s cap fuel (stages ρ x s n) = some R) :
    R = stages ρ x s (n + fuel) := by
  induction fuel generalizing n with
  | zero => contradiction
  | succ k ih =>
    simp only [search] at h
    split at h
    · rename_i hl
      have he := expanded_eq ρ x s _ (stages_nodup ρ x s n) hl
      exact (Option.some.inj h).symm.trans (padded ρ x s n he (k+1)).symm
    split at h
    · rw [show n + (k+1) = n+1+k by omega]
      exact ih (n := n+1) h
    contradiction

theorem representatives_stages (h : representatives ρ x s cap = some R) :
    R = stages ρ x s cap := by
  simpa only [Nat.zero_add] using search_padded (n := 0) h

end GI.Tables.Bounded

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Direct

open Formula Image GI.Faithful GI.Tables.Bounded GI.RAM.First.Affine.Chart

variable {α : Type} {Γ : Context α} {m c : α → ℕ}
    {G X : α → Type} [∀ a, Group (G a)] [∀ a, DecidableEq (X a)]
    {ρ : ∀ a, RightAction (G a) (X a)} {v : ∀ a, X a}
    {f : ∀ a, G a →* Perm (m a)}

theorem orbit (s L : ∀ a, List (G a)) (hm : Num Γ m) (hc : Num Γ c)
    (hs : PermList Γ (fun a => (s a).map (f a))) (he : Seed.Matches Γ ρ v f)
    (hr : ∀ a, representatives (ρ a) (v a) (s a) (c a) = some (L a)) :
    PermList Γ (fun a => (L a).map (f a)) := by
  have eq := fun a => representatives_stages (hr a)
  have lim (a : α) : (Sift.stages (ρ a) (v a) (s a) (c a)).length ≤ c a := by
    rw [← eq a]
    exact (representatives_valid (hr a)).1
  apply Word.congr (Seed.stages ρ v f s hm hc hs lim he)
  intro a
  simp only [eq a]

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Direct
