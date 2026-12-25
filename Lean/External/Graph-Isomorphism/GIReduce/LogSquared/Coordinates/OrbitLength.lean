module

public import GITheory.LogSquared.Classical.UnionOrbits

@[expose] public section

/-! # A cover bounds the precise list used in each concatenation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native


open GI.FiniteAlgebra GI.LogSquared.Classical GI.LogSquared.Classical.Natural Module Submodule Sift
namespace TensorIndex

theorem orbitLength {E V J : Type} [Field E] [AddCommGroup V] [Module E V]
    [Group J] [DecidableEq V] (Q : ProjectiveRight E J V) (fs : List (Dual E V))
    (s : List J) (x : V) (n : ℕ) (hf : Spans E fs) (hn : x ≠ 0)
    (hc : Covered (Q.subspaces.act (E ∙ x)) n) :
    (readLines Q x (search Q fs x s n)).length ≤ n := by
  classical
  rw [readLines,List.length_map,search_eq Q hf hn]
  exact width _ _ hc (stages_nodup Q.subspaces (E ∙ x) s n)

end TensorIndex

end GI.LogSquared.Coordinates.Native
end
