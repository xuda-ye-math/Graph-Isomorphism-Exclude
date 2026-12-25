module

public import GIReduce.Bound.Intersection.Encoding

@[expose] public section

/-!
# Replies on a numbered permutation cover

All auxiliary answers consist of either an empty set or one compact
coset. The permutation table does not identify distinct replies, even
when the action represented by the cover has an invisible kernel.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs

open GI.Faithful

variable {G : Type} [Group G] {n : ℕ} (ρ : G →* Perm n)

def response (a : Option (GeneratorCoset G)) : Bits :=
  (Payload.cosetCodec n).option.put (a.map (GeneratorCoset.project ρ))

theorem response_injective (h : Function.Injective ρ) :
    Function.Injective (response ρ) := by
  intro a b he
  have e := (Payload.cosetCodec n).option.injective he
  cases a with
  | none => cases b <;> first | rfl | cases e
  | some x =>
    cases b with
    | none => cases e
    | some y =>
      obtain ⟨xs,u⟩ := x
      obtain ⟨ys,v⟩ := y
      have e' := Option.some.inj e
      have hs : xs = ys :=
        (List.map_injective_iff.mpr h) (congrArg GeneratorCoset.generators e')
      have hu : u = v := h (congrArg GeneratorCoset.rep e')
      rw [hs,hu]

theorem response_length (a : Option (GeneratorCoset G))
    (h : ∀ z, a = some z → z.generators.length ≤ n^2) :
    (response ρ a).length ≤ 1 + (Payload.listBound n + Payload.permBound n) := by
  cases a with
  | none => exact Nat.le_add_right _ _
  | some z =>
    have hz := Payload.coset_length (z.project ρ)
      (by rw [GeneratorCoset.project,List.length_map]; exact h z rfl)
    change ((Payload.cosetCodec n).put (z.project ρ)).length + 1 ≤ _
    rw [Nat.add_comm]
    exact Nat.add_le_add_left hz _

end GI.Quartic.Large.Linear.Jobs
