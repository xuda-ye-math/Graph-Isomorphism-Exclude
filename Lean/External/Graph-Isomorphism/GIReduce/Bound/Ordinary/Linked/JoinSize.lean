module

public import GIReduce.Bound.Ordinary.Linked.Bundle

@[expose] public section

/-!
# Bounding the lists before component compression

There is at most one target branch per original row. Each nonempty
branch contributes its generators and one translated representative.
These estimates do not require that the input branches be correct.
-/

namespace GI.Faithful.Linked.Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n l : ℕ} (t : Input d m s k n G Q)
    (A : Parts t.S.rows (Fin l)) (M : Tables.Cells G k) (i j : Fin k)

theorem target_lengths (h : ShortRows M m) :
    ((t.targets A M i j).filterMap id).length ≤ k ∧
      ∀ v ∈ (t.targets A M i j).filterMap id, v.generators.length ≤ m^2 := by
  constructor
  · exact (List.length_filterMap_le _ _).trans (by simp [targets])
  intro v hv
  obtain ⟨w,hw,he⟩ := List.mem_filterMap.mp hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
  simp only [id_eq] at he
  split at he
  · exact h i x v he
  contradiction

private theorem success_length (L : List (GeneratorCoset G)) (hk : L.length ≤ k)
    (hl : ∀ v ∈ L, v.generators.length ≤ m^2) {z : GeneratorCoset G}
    (hz : GeneratorCoset.mergeSuccesses L = some z) : z.generators.length ≤ k*m^2+k := by
  cases L with
  | nil => contradiction
  | cons v L =>
    rw [GeneratorCoset.mergeSuccesses,Option.some.injEq] at hz
    subst z
    simp only [GeneratorCoset.length_mergeList]
    exact Nat.add_le_add ((Query.map_sum_le _ _ _ hl).trans (Nat.mul_le_mul_right _ hk)) hk

private theorem pick_length {N : ℕ} (hN : 2 ≤ N) (hm : m+1 ≤ N) (hk : k+1 ≤ N)
    {s : List G} (hg : s.length ≤ N) (L : List (Answer G))
    (h : (L.filterMap id).length ≤ k ∧ ∀ v ∈ L.filterMap id, v.generators.length ≤ m^2)
    (p q : Prop) [Decidable p] [Decidable q] {z : GeneratorCoset G}
    (hz : (if p then GeneratorCoset.merge L else
      if q then some (GeneratorCoset.mk s 1) else none) = some z) :
    z.generators.length ≤ N^4 := by
  split at hz
  · unfold GeneratorCoset.merge at hz
    have hs : z.generators.length ≤ k*m^2+k := success_length _ h.1 h.2 hz
    have h₁ : k ≤ N^1 := Tables.Size.one (le_of_lt hk)
    have h₂ : m^2 ≤ N^2 := Nat.pow_le_pow_left (le_of_lt hm) 2
    have h₃ : k*m^2 ≤ N^3 := Tables.Size.mul h₁ h₂
    exact hs.trans (Tables.Size.plus hN h₃ h₁)
  split at hz
  · rw [← Option.some.inj hz]
    exact (Tables.Size.one hg).trans (Nat.pow_le_pow_right (by omega : 0 < N) (by decide : 1 ≤ 4))
  cases hz

theorem joined_length (h : ShortRows M m) {z : GeneratorCoset G}
    (hz : t.joined A M i j = some z) : z.generators.length ≤ t.width^4 := by
  obtain ⟨hm,_,hk,_,hg,_⟩ := t.dimensions
  exact pick_length t.minWidth hm hk hg _ (t.target_lengths A M i j h) (A.head i = i) (i = j) hz

end GI.Faithful.Linked.Input
