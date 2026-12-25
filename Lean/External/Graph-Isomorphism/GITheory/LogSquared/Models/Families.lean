module

public import GITheory.LogSquared.Models.Unitary
public import GITheory.LogSquared.Models.Orthogonal

@[expose] public section

/-!
# A polynomial order certificate or a sized classical model
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

omit [Group.IsPerfect T] in
theorem classical_cases (hc : Simple.ClassicalFamily T) : Cheap T ∨ Large T := by
  rcases hc with hl | hs | hu | ho
  · exact linear hl
  · exact symplectic hs
  · exact unitary_case hu
  · exact orthogonal_case ho

/-- The alternative is uniform in all faithful actions of this simple group.
Ranks below the threshold are absorbed into the polynomial case. -/
theorem families (h : CFSG) (ha : ¬ Simple.NaturalAlternating T) : Cheap T ∨ Large T := by
  rcases h.alternatives T with (hn | hc | he) | hs
  · exact (ha hn).elim
  · exact classical_cases hc
  · left
    intro d hd
    exact exceptional he hd
  · left
    intro d hd
    exact sporadic hs hd

theorem forced_model (h : CFSG) (ha : ¬ Simple.NaturalAlternating T)
    {d : ℕ} (hd : EmbedsSym d T) (ho : d ^ orderPower < Nat.card T) : Large T :=
  (families h ha).resolve_left fun hw => ho.not_ge (hw hd)

end GI.LogSquared.Models

