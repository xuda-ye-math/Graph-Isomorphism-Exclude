module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Linear
public import GITheory.Vector.Homogeneous.Split.Basic
public import GITheory.Abelian.Types.Class
public import GIReduce.Bound.Ordinary.TopPrincipal.Request

@[expose] public section

/-!
# Homogeneous tasks with a retained permutation cover

The cover can have an arbitrary invisible part. The top and the
supporting points expose the denoted image. A simple kernel model
enters only through the correctness certificate, never as a chosen
basis in the algorithm.
-/

noncomputable section

namespace GI.Vector.Homogeneous

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Faithful.Ordinary.Frame.Mixed
open GI.Abelian.Types GI.Height Module

variable {p d n u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

structure Relative (N : GI.Vector.Affine.Frame.{0,0} p P d) (u w t : ℕ) where
  G : Type
  [group : Group G]
  [finite : Finite G]
  Q : Type
  [topGroup : Group Q]
  [topFinite : Finite Q]
  denote : N.G →* G
  onto : Function.Surjective denote
  bounded : GammaHat d G
  top : G →* Q
  projects : Function.Surjective top
  linear : LinearRight (ZMod p) G N.V
  acts : ∀ g x, linear.act (denote g) x = N.action.act g x
  faithful : Function.Injective (linear.left.comp top.ker.subtype)
  model : ∃ D : Split.Model linear top.ker, Function.Injective D.σ ∧ finrank (ZMod p) D.U = u
  positive : 0 < u
  output : N.G →* Equiv.Perm (Fin t)
  localPart : N.G →* Equiv.Perm (Fin w)
  supported : output.ker ⊓ localPart.ker ≤ denote.ker
  reads : ∀ g, output g = 1 ↔ top (denote g) = 1
  roots : List N.G
  kernel : listGroup roots = output.ker

attribute [instance] Relative.group Relative.finite Relative.topGroup Relative.topFinite

namespace Relative

variable (A : Relative N u w t)

def profile := Vector.state A.top.ker A.Q p u w (Fintype.card P) t

theorem profile_congr {K T : Type} [Group K] [Finite K] [Finite T]
    (f : A.top.ker ≃* K) (h : Nat.card A.Q = Nat.card T) :
    A.profile = Vector.state K T p u w (Fintype.card P) t := by
  rw [profile,Vector.state,Vector.state,potential.congr f,Nat.card_congr f.toEquiv,h]

theorem relative_kernel : listGroup A.roots = (A.top.comp A.denote).ker := by
  rw [A.kernel]
  ext g
  exact A.reads g

theorem top_order : Nat.card A.output.range = Nat.card A.Q := by
  obtain ⟨f⟩ := images_equiv A.output (A.top.comp A.denote) (A.kernel.symm.trans A.relative_kernel)
  have ht : (A.top.comp A.denote).range = ⊤ := MonoidHom.range_eq_top.mpr (A.projects.comp A.onto)
  exact Nat.card_congr (f.trans ((MulEquiv.subgroupCongr ht).trans Subgroup.topEquiv)).toEquiv

theorem solution (x y : N.V) :
    A.denote ⁻¹' {g | A.linear.act g x = y} = {g | N.action.act g x = y} := by
  ext g
  simp only [Set.mem_preimage,Set.mem_ofPred_eq,A.acts]

theorem root_class : GammaHat d A.top.ker := A.bounded.subgroup A.top.ker

theorem kernel_order :
    Nat.card A.top.ker ≤ Nat.card A.G := A.top.ker.card_le_card_group

end Relative

end GI.Vector.Homogeneous
