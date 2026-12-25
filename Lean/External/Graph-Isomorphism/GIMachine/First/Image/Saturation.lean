module

public import GITheory.Bound.Layers.Orbit
public import GITheory.Table.BoundedSchreier

@[expose] public section

/-!
# The ordered transversal at saturation

A stable Schreier search leaves its list unchanged. The prefix property
shows equality of lists when two stages have equal length. Thus stopping
at the first stable round and running to the full orbit width produce
the very same ordered representatives.
-/

namespace GI.RAM.First.Image

open GI.Sift GI.Tables.Bounded

variable {G X Y : Type} [Group G] [DecidableEq X] [DecidableEq Y]
    (ρ : RightAction G X) (x : X) (σ : RightAction G Y) (y : Y)

theorem same_prune (h : ∀ g t : G, ρ.act x g = ρ.act x t ↔ σ.act y g = σ.act y t)
    (l : List G) : prune ρ x l = prune σ y l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [prune,prune,ih]
    simp only [ne_eq,h]

theorem same_stages (h : ∀ g t : G, ρ.act x g = ρ.act x t ↔ σ.act y g = σ.act y t)
    (s : List G) (i : ℕ) : stages ρ x s i = stages σ y s i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [stages,stages,ih,same_prune ρ x σ y h]

variable (s : List G) {m n : ℕ}

theorem stable (h : (stages ρ x s (m+1)).length ≤ (stages ρ x s m).length)
    (hle : m ≤ n) : stages ρ x s m = stages ρ x s n := by
  have stop := (stages_extend ρ x s (Nat.le_succ m)).sublist.eq_of_length_le h
  induction n,hle using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    rw [stages, ← ih]
    exact stop

theorem representatives_eq (bound : ∀ i, (stages ρ x s i).length ≤ n)
    (exact_size : (stages ρ x s n).length = n) (cap : ℕ) :
    representatives ρ x s cap = if n ≤ cap then some (stages ρ x s n) else none := by
  have success (l : List G) (hl : representatives ρ x s cap = some l) :
      n ≤ cap ∧ l = stages ρ x s n := by
    have hc : 0 < cap := by
      cases cap with
      | zero => contradiction
      | succ _ => exact Nat.succ_pos _
    obtain ⟨hb,i,rfl,hi⟩ := search_success (n := 0) hl (by change 1 ≤ cap; omega)
    have he : stages ρ x s i = stages ρ x s n := by
      rcases le_total i n with h|h
      · exact stable ρ x s hi h
      · exact ((stages_extend ρ x s h).sublist.eq_of_length_le
          ((bound i).trans exact_size.ge)).symm
    rw [he,exact_size] at hb
    exact ⟨hb,he⟩
  split
  · rename_i hn
    obtain ⟨l,hl⟩ := representatives_complete (fun i => (bound i).trans hn)
    rw [hl,(success l hl).2]
  · rename_i hn
    cases he : representatives ρ x s cap with
    | none => rfl
    | some l => exact (hn (success l he).1).elim

end GI.RAM.First.Image
