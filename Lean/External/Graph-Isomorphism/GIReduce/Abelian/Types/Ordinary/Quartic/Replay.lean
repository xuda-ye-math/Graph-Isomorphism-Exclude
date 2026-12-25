module

public import GIReduce.Abelian.Types.Ordinary.Quartic.History
public import GIReduce.Abelian.Types.Ordinary.Quartic.Principal

@[expose] public section

/-!
# The principal history guard disappears on genuine executions

Only answers to non-preliminary requests occur in the hypothesis.
In particular there is no appeal to the answer of the action whose
implementation is being recovered.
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
    (ok : ∀ i ∈ (q.runStamped F hu ha he x).requests f,
      (∀ y b, i ≠ (.preliminary y,b)) → q.markGood F hu ha i (f i))
    (b : Tables.Answer (q.Γ F)) (y : q.PrincipalRequest F hu ha)
    (seen : (.preliminary y,b) ∈ (q.runStamped F hu ha he x).requests f)

include ok seen in
theorem stamped_gate : q.principalGate F hu ha b y := by
  rw [q.stamped_trace] at ok seen
  have before : q.LinearBefore F hu ha he x (q.readMarked F hu ha f) := by
    intro i hi h
    have hfirst := ok _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
    cases i with
    | compare | probe => exact (hfirst (fun _ _ h => nomatch h)).1
    | table => exact hfirst (fun _ _ h => nomatch h)
    | preliminary z => exact (h z rfl).elim
  obtain ⟨i,hi,hi'⟩ := List.mem_map.mp seen
  cases i with
  | compare | probe | table => cases hi'
  | preliminary z =>
    cases hi'
    exact ⟨q.saved_valid F hu ha he x f before y hi,
      q.linear_ready F hu ha he x (q.readMarked F hu ha f) before y hi⟩

open GI.Tasks GI.Faithful.Ordinary.Frame

universe i u

variable {parent : Internal d} {R : Ordinary.Frame parent} {c : Rules}
    {A : GI.Tasks.Branch.{i,u,0}} {z : A.Node}
    (go : A.Calls (fun p : R.Request c => p.val.Reply) z) (work calls : ℕ)

include ok seen in
theorem replay_principal
    (next : q.ProbeGood F hu ha b →
      (q.principalDirect F hu ha he b).pairedHandlers y (q.principalLifts F hu ha he b y)
        (q.principalInterpret F hu ha) (q.principalGate F hu ha b y)
        go (q.principalMass F) work calls) :
    GI.Abelian.Preliminary.Cover.Chart.onHistory (fun h : q.principalGate F hu ha b y => h.1) next =
      next (q.stamped_gate F hu ha he x f ok b y seen).1 :=
  GI.Abelian.Preliminary.Cover.Chart.onHistory_eq _ _ _

end GI.Faithful.Ordinary.Elementary.Task
