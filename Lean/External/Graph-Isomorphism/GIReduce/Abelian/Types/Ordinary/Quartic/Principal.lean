module

public import GITheory.FPT.Classification
public import GIReduce.Abelian.Types.Ordinary.Quartic.Direct
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Cut

@[expose] public section

/-!
# The direct preliminary chart of a principal ticket

The saved probe is used to compute the denominator. Computing the
lifts, choosing the branch and compressing the answer do not require
the probe to be valid. Its validity is used in the proof of the cut.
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

attribute [local instance] typeFintype

@[instance_reducible] def typeDecidable : DecidableEq (q.Label F) :=
  labelEq q.leaf.frame (q.gamma F)

attribute [local instance] typeDecidable

variable (b : Tables.Answer (q.Γ F)) (y : q.PrincipalRequest F hu ha)

def principalLifts :
    GI.Faithful.Lifts (q.principalDirect F hu ha he b).top y.left :=
  GI.Faithful.Lifts.compute (q.PrincipalCover F hu ha).subtype (q.top F).range.subtype
    (q.PrincipalCover F hu ha).subtype_injective (q.top F).range.subtype_injective
    (q.principalDirect F hu ha he b).top y.first

def principalGate := q.ProbeGood F hu ha b ∧ q.LinearReady F hu ha y

def principalCenter := (q.principalDirect F hu ha he b).denotedCenter
  (q.principalInterpret F hu ha)

def principalScript :=
  (q.principalDirect F hu ha he b).transcript y (q.principalLifts F hu ha he b y)

theorem principal_script_spec (h : q.principalGate F hu ha b y) :
    Spec y (q.principalInterpret F hu ha) (q.principalCenter F hu ha he b)
      (q.principalScript F hu ha he b y) :=
  (q.principal_direct_valid F hu ha he b h.1).run_spec (K := q.TypeGroup F)
    (q.principal_moves F) (image_iso q.leaf.simple) y (q.principalLifts F hu ha he b y)
    h.2.2 h.2.1

theorem principal_cut (h : q.ProbeGood F hu ha b) :
    let C := q.principalDirect F hu ha he b
    C.Cut (q.principalInterpret F hu ha) ((q.orbitProjection F).top q.leaf.frame.action)
      ((q.orbitProjection F).kernelProduct q.leaf.frame.action) C.relations :=
  (q.principal_direct_valid F hu ha he b h).cut (K := q.TypeGroup F)
    (q.principal_moves F) (image_iso q.leaf.simple)

theorem principal_center_bound (h : q.ProbeGood F hu ha b)
    (models : GI.CFSG.Factors) :
    GI.Abelian.Preliminary.Cover.Chart.CenterBound (q.principalCenter F hu ha he b)
      ((q.orbitProjection F).top q.leaf.frame.action) (q.principalMass F) := by
  rw [← q.total_mass F]
  exact (q.principal_direct_valid F hu ha he b h).center_control (K := q.TypeGroup F)
    (q.principal_moves F) (image_iso q.leaf.simple) models (v := q.typeWeight F)
    (q.type_admissible F)

end GI.Faithful.Ordinary.Elementary.Task
