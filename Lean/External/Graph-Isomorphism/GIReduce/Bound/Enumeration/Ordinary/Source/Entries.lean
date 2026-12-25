module

public import GIReduce.Bound.Enumeration.Ordinary.Source.Inheritance
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Entries
public import GIReduce.Vector.Homogeneous.Quartic.Split.Probe.Fragment
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Descent.Build

@[expose] public section

/-!
# The source at all entries of the relative affine solver

The two initial entries use the elementary section of the exact
ordinary frame. A nonzero comparison restricts to its actual block.
The probe uses the regular module of the operator algebra. Evaluation
at all vectors embeds that algebra into copies of the old module,
so repeated probes preserve the same source degree.
-/

namespace GI.Vector.Source.Sourced

open GI.FiniteAlgebra GI.Vector.Affine GI.Abelian.Types

variable {p n d : ℕ} [Fact p.Prime] {G D V : Type} [Group G] [Group D]
    [AddCommGroup V] [Module (ZMod p) V] {ρ : LinearRight (ZMod p) G V}

theorem comap (h : Sourced ρ n) (f : D →* G) : Sourced (ρ.comap f) n :=
  h.submodule f LinearMap.id (fun _ _ e => e) (fun _ _ => rfl)

theorem regular [Finite V] (h : Sourced ρ n) : Sourced (Regular.lifted ρ) n :=
  h.family (MonoidHom.id G) ρ.evaluate
    (fun _ e => Subtype.ext (LinearMap.ext fun i => e i)) (fun _ _ _ => rfl)

variable {P : Type} [Fintype P] {N : Frame.{0,0} p P d} (h : Sourced N.action n)

include h

theorem upper (C : N.Cut) : Sourced C.upper.action n :=
  h.quotient (MonoidHom.id N.G) C.U.mkQ C.U.mkQ_surjective (fun _ _ => rfl)

theorem lower (C : N.Cut) (s : List N.G) : Sourced (C.lower.restrict s).action n :=
  h.submodule (listGroup s).subtype C.U.subtype C.U.subtype_injective (fun _ _ => rfl)

theorem child (C : N.Restriction) : Sourced C.child.action n :=
  h.quotient C.embed C.project C.onto C.equivariant

end GI.Vector.Source.Sourced

namespace GI.Vector.Homogeneous.Relative

open GI.Vector.Source

variable {p d n u w v : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w v)

theorem probe_sourced (h : Sourced N.action n) : Sourced A.probeFrame.action n :=
  (h.comap A.output.ker.subtype).regular

variable [Fintype I] [DecidableEq I] [DecidableEq P]
    (S : Split.System A.linear A.top.ker I) (i : I)

theorem block_sourced (h : Sourced N.action n) : Sourced (A.blockFrame S i).action n :=
  h.submodule (A.fix S i).subtype (S.W i).subtype (S.W i).subtype_injective
    (fun _ _ => rfl)

theorem block_probe_sourced (h : Sourced N.action n) :
    Sourced (A.child S i).probeFrame.action n :=
  (A.child S i).probe_sourced (A.block_sourced S i h)

end GI.Vector.Homogeneous.Relative

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Source GI.Abelian.Types GI.FiniteAlgebra.Solvable
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k m : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (a : q.Label F) (hm : j.measure ≤ m)

include hm

theorem leaf_sourced : Sourced q.leaf.frame.action (m ^ 39) :=
  q.origin.sourced j.base.domain.ρ.toPerm j.base.domain.faithful
    ((j.degree_le_measure.trans hm).trans (Nat.le_self_pow (by decide) _))

theorem comparison_sourced : Sourced (q.comparisonFrame F a).action (m ^ 39) :=
  (q.leaf_sourced hm).submodule (stabilizer a).subtype (part a).subtype
    (part a).subtype_injective (fun _ _ => rfl)

theorem probe_sourced : Sourced (q.probeFrame F a).action (m ^ 39) := by
  have h : Sourced (component a) (m ^ 39) :=
    (q.leaf_sourced hm).submodule (listGroup (q.gamma F)).subtype (part a).subtype
      (part a).subtype_injective (fun _ _ => rfl)
  exact h.regular

end GI.Faithful.Ordinary.Elementary.Task
