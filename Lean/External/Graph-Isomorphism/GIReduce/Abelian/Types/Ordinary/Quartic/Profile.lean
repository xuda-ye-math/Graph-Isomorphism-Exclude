module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Probe

@[expose] public section

/-!
# Exact profiles of the two homogeneous children

The image of the comparison top has the same order as the stabilizer
in the abstract quotient. The regular probe always has trivial top.
The support size is computed from the enumeration in both cases.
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

variable (a : q.Label F)

abbrev comparisonFrame := frame q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive a

abbrev probeFrame := regularFrame q.leaf.frame (q.gamma F) a

def comparisonInput :=
  compareInput q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive a (q.typeScan F hu ha)
    (q.orbitProjection F) (q.top F).range.subtype (q.top F).range.subtype_injective
    (q.top_class F he)

def kernelInput :=
  probeInput q.leaf.frame (q.gamma F) q.leaf.simple a (q.typeScan F hu ha)
    (q.orbitProjection F) (q.top F).range.subtype (q.top F).range.subtype_injective

theorem comparison_profile :
    (q.comparisonInput F hu ha he a).profile = q.compareState F hu ha a := by
  let A := q.comparisonInput F hu ha he a
  obtain ⟨f⟩ := kernel_iso a
  have h : Nat.card A.Q = Nat.card (q.compareTop F a) := A.top_order.symm
  rw [A.profile_congr (T := q.compareTop F a) f h,(q.typeScan F hu ha).site_length]
  rfl

theorem kernel_profile : (q.kernelInput F hu ha a).profile = q.probeState F hu ha a := by
  let A := q.kernelInput F hu ha a
  have ht : A.top.ker = ⊤ := top_unique fun _ _ => rfl
  let f := (MulEquiv.subgroupCongr ht).trans Subgroup.topEquiv
  rw [A.profile_congr (K := q.TypeGroup F a) (T := Unit) f rfl,(q.typeScan F hu ha).site_length]
  rfl

theorem comparison_roots :
    (q.comparisonInput F hu ha he a).roots.length ≤ (j.single hd).measure ^ 12 :=
  (kernelRows_length q.leaf.frame (q.gamma F) a).le.trans (q.gamma_length F)

theorem kernel_roots :
    (q.kernelInput F hu ha a).roots.length ≤ (j.single hd).measure ^ 12 :=
  (regular_length q.leaf.frame (q.gamma F) a).le.trans (q.gamma_length F)

end GI.Faithful.Ordinary.Elementary.Task
