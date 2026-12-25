module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Prefix
public import GIReduce.Abelian.Types.Ordinary.Quartic.Replay

@[expose] public section

/-!
# The saved denominator is the immediately preceding answer

No correctness assumptions on the preceding table or comparisons
are used to identify the saved answer.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Bound GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

attribute [local instance] typeFintype typeDecidable

variable (x : q.leaf.frame.V) (f : q.MarkedService F hu ha)
    (b : Tables.Answer (q.Γ F)) (y : q.PrincipalRequest F hu ha)
    (seen : (.preliminary y,b) ∈ (q.runStamped F hu ha he x).requests f)

include seen in
theorem stamped_suffix :
    (∃ (before : List (q.Mark F hu ha)) (I : q.LinearTable F),
        (q.runStamped F hu ha he x).requests f =
          before ++ [(.table I,none),(.probe (q.principalAnchor F),none),(.preliminary y,b)]) ∧
      b = f (.probe (q.principalAnchor F),none) := by
  rw [q.stamped_trace,q.linear_trace] at seen ⊢
  obtain ⟨i,hi,hi'⟩ := List.mem_map.mp seen
  cases i with
  | compare | probe | table => cases hi'
  | preliminary v =>
    cases hi'
    obtain ⟨I,hI⟩ := principal_suffix _ _ _ _ _ _ _ _ _ _ _ hi
    rw [hI,List.map_append]
    exact ⟨⟨_,I,rfl⟩,rfl⟩

include seen in
theorem recorded_probe
    (good : q.markGood F hu ha (.probe (q.principalAnchor F),none)
      (f (.probe (q.principalAnchor F),none))) :
    q.ProbeGood F hu ha b := by
  rw [(q.stamped_suffix F hu ha he x f b y seen).2]
  exact good.1

end GI.Faithful.Ordinary.Elementary.Task
