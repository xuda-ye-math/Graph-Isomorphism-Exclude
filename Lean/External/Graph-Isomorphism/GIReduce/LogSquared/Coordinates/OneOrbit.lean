module

public import GIReduce.LogSquared.Coordinates.OrbitRows
public import GITheory.LogSquared.Classical.PolarList

@[expose] public section

/-! # A singleton seed already produces distinct lines in the required order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module Submodule
open scoped _root_.Classical

namespace TensorIndex
variable {E V J : Type} [Field E] [AddCommGroup V] [Module E V] [Group J]
    [DecidableEq V] {forms : List (Dual E V)}

theorem preserveDistinct (hf : Spans E forms) (l : List V)
    (hn : ∀ x ∈ l, x ≠ 0) (hd : (Twist.Data.project E l).Nodup) :
    uniqueLines forms l = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hn
    obtain ⟨h,ht⟩ := List.nodup_cons.mp (show ((E ∙ x) :: Twist.Data.project E xs).Nodup from hd)
    have miss : ¬xs.any (equalLine forms x) = true := by
      intro e
      obtain ⟨y,hy,hey⟩ := List.any_eq_true.mp e
      exact h (List.mem_map.mpr ⟨y,hy,((equalLine_iff hf hn.1 (hn.2 y hy)).mp hey).symm⟩)
    rw [uniqueLines,ite_eq_right miss,ih hn.2 ht]

theorem oneOrbit (Q : ProjectiveRight E J V) (hf : Spans E forms)
    (s : List J) (n : ℕ) {x : V} (hx : x ≠ 0) :
    output Q forms s n [x] = readLines Q x (lineReps Q x s n) := by
  simp only [output,joined,List.flatMap_cons,List.flatMap_nil,List.append_nil,search_eq Q hf hx]
  apply preserveDistinct hf
  · intro y hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact (map_ne_zero_iff _ (Q.act j).injective).mpr hx
  · rw [Twist.Data.project,read_map]
    exact Sift.stages_nodup _ _ _ _

end TensorIndex
end GI.LogSquared.Coordinates.Native
end
