module

public import GIReduce.Bound.Height.Drop

@[expose] public section

/-!
# Enumerating the candidate sections

The scan starts at the supplied denominator. Every step at least
doubles the order of the current normal subgroup. Both the number of
retained sections and the number of atom or derived-subgroup steps
are bounded in terms of the faithful permutation degree.
-/

namespace GI.Height.Compute

open Service Subgroup Vector.Affine.Search Function

variable {G T : Type} [Group G] [Group T] {n : ℕ}

structure Scan (B : Node G n) (k : ℕ) where
  found : List (Factor G n)
  above : ∀ x ∈ found, B.group ≤ x.B
  complete : ∀ {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T] (p : G →* T),
    Surjective p → B.group ≤ p.ker → ∃ x ∈ found, Drops x.B x.U p
  rounds : ℕ
  steps : ℕ
  length : found.length ≤ rounds
  depth : rounds ≤ k
  cost : steps ≤ rounds * (n ^ 2 + 1)

namespace Scan

variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq G] (D : Domain G X)
    (s : List G) (hs : listGroup s = ⊤)

def finish (B : Node G n) (k : ℕ) (h : B.group = ⊤) : Scan B k where
  found := []
  above _ hx := False.elim (List.not_mem_nil hx)
  complete := by
    intro T _ _ _ p hp hk
    rw [h] at hk
    obtain ⟨t,ht⟩ := exists_ne (1 : T)
    obtain ⟨g,rfl⟩ := hp t
    exact (ht (MonoidHom.mem_ker.mp (hk (mem_top g)))).elim
  rounds := 0
  steps := 0
  length := le_rfl
  depth := Nat.zero_le _
  cost := Nat.zero_le _

def advance {k : ℕ} (B : Node G (Fintype.card X)) (u : B.Head)
    (r : Scan u.upper k) : Scan B (k+1) where
  found := (Candidate.filter D s hs B u).toList ++ r.found
  above := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have he := Candidate.filter_sound D s hs B u (Option.mem_toList.mp hx)
      exact he.1.symm ▸ le_rfl
    exact u.strict.le.trans (r.above _ hx)
  complete := by
    intro T _ _ _ p hp hk
    by_cases hu : u.upper.group ≤ p.ker
    · obtain ⟨x,hx,hd⟩ := r.complete p hp hu
      exact ⟨x,List.mem_append_right _ hx,hd⟩
    have hd : Drops B.group u.upper.group p := ⟨hk,hu⟩
    obtain ⟨x,hx⟩ := Candidate.filter_complete D s hs B u hp hd
    obtain ⟨ha,hb⟩ := Candidate.filter_sound D s hs B u hx
    refine ⟨x,List.mem_append_left _ (Option.mem_toList.mpr hx),?_⟩
    change Drops x.lower.group x.upper.group p
    rwa [ha,hb]
  rounds := r.rounds + 1
  steps := r.steps + u.steps
  length := by
    rw [List.length_append, Nat.add_comm]
    apply Nat.add_le_add r.length
    cases Candidate.filter D s hs B u <;> simp
  depth := Nat.succ_le_succ r.depth
  cost := by rw [Nat.succ_mul]; exact Nat.add_le_add r.cost u.bound

def loop (k : ℕ) (B : Node G (Fintype.card X))
    (h : Nat.card G ≤ 2 ^ k * Nat.card B.group) : Scan B k := by
  have : Finite G := Finite.of_injective _ D.faithful
  cases k with
  | zero =>
    rw [pow_zero,one_mul] at h
    exact finish B _ (B.group.eq_top_of_card_eq (le_antisymm B.group.card_le_card_group h))
  | succ k =>
    if he : B.includes D s then
      have hl := (B.includes_iff D s).mp he
      rw [hs] at hl
      exact finish B _ (top_unique hl)
    else
      have hB : B.group ≠ ⊤ := fun hb => he ((B.includes_iff D s).mpr (hb ▸ le_top))
      let u := B.oneStep D s hs hB
      have h' : Nat.card G ≤ 2 ^ k * Nat.card u.upper.group := by
        rw [pow_succ,mul_assoc] at h
        exact h.trans (Nat.mul_le_mul_left _ (subgroup_doubles u.strict))
      exact advance D s hs B u (loop k u.upper h')

def run (B : Node G (Fintype.card X)) : Scan B (Fintype.card X ^ 2) :=
  loop D s hs _ B (by
    have hl := card_le_degree_pow D.ρ D.faithful
    rw [← pow_two,show Nat.card X = Fintype.card X from Nat.card_eq_fintype_card] at hl
    have : Finite G := Finite.of_injective _ D.faithful
    exact hl.trans (Nat.le_mul_of_pos_right _ Nat.card_pos))

end Scan
end GI.Height.Compute

