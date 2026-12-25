module

public import GIReduce.LogSquared.Coordinates.Assemble

@[expose] public section

/-!
# Retaining the old label and its stabilizer
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section

variable {G : Type} [Group G] {ρ : LinearRight E G V} {D : Decomposition ρ}

namespace Refinement

variable [DecidableEq E] (R : Refinement D) (S : D.Scheme)
    (hd : 0 < finrank E V)


theorem prior_onto : Function.Surjective (R.prior S hd) := by
  intro l
  have hn (x : D.X) : Nonempty (R.extra x).I := by
    have _ := slot_nontrivial hd D x
    exact Combine.inhabited _
  exact ⟨fun x => (l x,Classical.choice (hn x)),rfl⟩

theorem prior_equivariant (a : R.Joint S hd) (g : G) :
    R.prior S hd ((R.scheme S hd).labels.act a g) =
      S.labels.act (R.prior S hd a) g := rfl

theorem prior_stabilizer (a : R.Joint S hd) :
    (R.scheme S hd).labels.stabilizer a ≤ S.labels.stabilizer (R.prior S hd a) := by
  intro g hg
  exact congrArg (R.prior S hd) (show (R.scheme S hd).labels.act a g = a from hg)

theorem prior_match (a b : R.Joint S hd) (g : G)
    (hg : (R.scheme S hd).labels.act a g = b) :
    S.labels.act (R.prior S hd a) g = R.prior S hd b :=
  congrArg (R.prior S hd) hg

theorem full_output :
    let A := (R.scheme S hd).family
    (∀ a, Function.Surjective (A.q a)) ∧
    Function.Injective (fun v a => A.q a v) ∧
    (∀ a b g (hg : A.labels.act a g = b) v,
      A.transfer g hg (A.q a v) = A.q b (ρ.act g v)) ∧
    (∀ a b c g h (hg : A.labels.act a g = b) (hh : A.labels.act b h = c)
      (hk : A.labels.act a (g*h) = c) w,
      A.transfer (g*h) hk w = A.transfer h hh (A.transfer g hg w)) := by
  intro A
  exact ⟨A.onto,A.joint,fun _ _ _ hg => A.transfer_eq hg,
    fun _ _ _ _ _ hg hh hk => A.transfer_mul hg hh hk⟩

end Refinement
end

end GI.LogSquared.Coordinates

