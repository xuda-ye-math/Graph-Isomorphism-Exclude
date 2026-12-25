module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Arrival

@[expose] public section

/-!
# Computable breadth-first walk selection

Given an explicit list containing every vertex, layer-by-layer relaxation
constructs a `Guide` returning a walk of length at most `n` for every
`n`-reachable pair. This also makes reachability and option membership
decidable without choice.
-/

set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

namespace Network

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (N : Network F G I C) [DecidableEq I] [∀ i j, Decidable (N.adj i j)]

def pick (i : I) (prev : ∀ k, Option (N.Walk i k)) (j : I) : List I → Option (N.Walk i j)
  | [] => none
  | k :: ks =>
    match prev k with
    | some p => if h : N.adj k j then some (p.push h) else pick i prev j ks
    | none => pick i prev j ks

def layer (vs : List I) : ℕ → (i j : I) → Option (N.Walk i j)
  | 0, i, j => if h : i = j then some (h ▸ .nil i) else none
  | n + 1, i, j =>
    match layer vs n i j with
    | some p => some p
    | none => N.pick i (layer vs n i) j vs

omit [DecidableEq I] in
theorem pick_some {i j : I} {prev : ∀ k, Option (N.Walk i k)} {ks : List I} {q : N.Walk i j}
    (h : N.pick i prev j ks = some q) :
    ∃ k ∈ ks, ∃ p, prev k = some p ∧ ∃ e : N.adj k j, q = p.push e := by
  induction ks with
  | nil => cases h
  | cons k ks ih =>
    unfold pick at h
    cases hk : prev k with
    | none =>
      rw [hk] at h
      obtain ⟨k', hmem, p, hp, e, hq⟩ := ih h
      exact ⟨k', List.mem_cons_of_mem k hmem, p, hp, e, hq⟩
    | some p =>
      rw [hk] at h
      dsimp only at h
      by_cases hadj : N.adj k j
      · rw [dite_eq_left hadj] at h
        cases h
        exact ⟨k, List.mem_cons_self, p, hk, hadj, rfl⟩
      · rw [dite_eq_right hadj] at h
        obtain ⟨k', hmem, p', hp', e, hq⟩ := ih h
        exact ⟨k', List.mem_cons_of_mem k hmem, p', hp', e, hq⟩

omit [DecidableEq I] in
theorem pick_isSome {i j k : I} {prev : ∀ k, Option (N.Walk i k)} {ks : List I}
    {p : N.Walk i k} (hk : k ∈ ks) (hp : prev k = some p) (e : N.adj k j) :
    (N.pick i prev j ks).isSome = true := by
  induction ks with
  | nil => cases hk
  | cons a ks ih =>
    unfold pick
    cases ha : prev a with
    | none =>
      rcases List.mem_cons.mp hk with rfl | hmem
      · rw [ha] at hp; cases hp
      · exact ih hmem
    | some q =>
      dsimp only
      by_cases hadj : N.adj a j
      · rw [dite_eq_left hadj]; rfl
      · rw [dite_eq_right hadj]
        rcases List.mem_cons.mp hk with rfl | hmem
        · exact (hadj e).elim
        · exact ih hmem

theorem layer_length (vs : List I) :
    ∀ {n : ℕ} {i j : I} {w : N.Walk i j}, N.layer vs n i j = some w → w.length ≤ n
  | 0, i, j, w, h => by
    unfold layer at h
    by_cases hij : i = j
    · subst hij
      rw [dite_eq_left rfl] at h
      cases h
      simp [Walk.length]
    · rw [dite_eq_right hij] at h
      cases h
  | n + 1, i, j, w, h => by
    unfold layer at h
    cases hn : N.layer vs n i j with
    | some p =>
      rw [hn] at h
      cases h
      exact (layer_length vs hn).trans (Nat.le_succ n)
    | none =>
      rw [hn] at h
      obtain ⟨k, _, p, hp, e, rfl⟩ := N.pick_some h
      rw [Walk.length]
      exact Nat.succ_le_succ (layer_length vs hp)

theorem layer_isSome_iff {vs : List I} (hvs : ∀ i, i ∈ vs) {n : ℕ} {i j : I} :
    (N.layer vs n i j).isSome = true ↔ N.Reach n i j := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    exact ⟨w, N.layer_length vs hw⟩
  · induction n generalizing j with
    | zero =>
      intro h
      obtain rfl := (N.reach_zero).mp h
      simp [layer]
    | succ n ih =>
      intro h
      obtain ⟨k, hk, hstep⟩ := last_iff.mp h
      unfold layer
      cases hn : N.layer vs n i j with
      | some p => rfl
      | none =>
        rcases hstep with rfl | e
        · have hs := ih hk
          rw [hn] at hs
          cases hs
        · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (ih hk)
          exact N.pick_isSome (hvs k) hp e

def bfs {vs : List I} (hvs : ∀ i, i ∈ vs) : N.Guide where
  take h := (N.layer vs _ _ _).get ((N.layer_isSome_iff hvs).mpr h)
  bound _ := N.layer_length vs (Option.some_get _).symm

def decidableReach {vs : List I} (hvs : ∀ i, i ∈ vs) (n : ℕ) (i j : I) :
    Decidable (N.Reach n i j) :=
  decidable_of_iff ((N.layer vs n i j).isSome = true) (N.layer_isSome_iff hvs)

def decidableLast {vs : List I} (hvs : ∀ i, i ∈ vs) (n : ℕ) (i j k : I) :
    Decidable (N.Last n i j k) :=
  letI := N.decidableReach hvs n i k
  inferInstanceAs (Decidable (N.Reach n i k ∧ (k = j ∨ N.adj k j)))

end Network
end GI.Auxiliary.SingleExponential.Operators.Paths
