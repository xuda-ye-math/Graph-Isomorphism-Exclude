module

public import GIReduce.Bound.Ordinary.Enlarge.Pair

@[expose] public section

/-!
# Independence of the expanded kernel classes

In the grouped expansion, silence on any original row implies
silence on its entire kernel class. Restricting to that class
gives a common action there and no action outside it.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A : x.Side)

abbrev label (i : Fin k) := A.presented.labels.label i

def silent (i : Fin k) (g : A.Hull) : Prop :=
  ∀ t, x.P.owner t = i → (A.point g)⁻¹ t = t

theorem silent_one (i : Fin k) : A.silent i 1 := by
  intro t _
  rw [map_one,inv_one,Equiv.Perm.one_apply]

theorem silent_iff (i : Fin k) (g : A.Hull) :
    A.silent i g ↔ ∀ t, x.P.owner t = i → A.point g t = t := by
  unfold silent
  exact forall_congr' fun t => forall_congr' fun _ =>
    (A.point g).symm_apply_eq.trans eq_comm

theorem silent_patch (i : Fin k) (g : A.Hull) (hg : A.read g = 1) :
    A.silent i g ↔ A.E.P.patch (A.label i) ⟨g,hg⟩ = 1 := by
  rw [A.silent_iff,A.E.P.patch_one]
  constructor
  · intro he
    obtain ⟨u,hu,hv⟩ := A.E.P.replay g (A.label i)
    have hi : u ∈ A.presented.P.original.rowKernel i := by
      refine ⟨hu.trans hg,fun t ht => (A.presented.P.fixed_iff u t).mpr ?_⟩
      exact (hv t (congrArg A.label ht)).trans (he t ht)
    intro t ht
    have hrow := (A.presented.label_iff (x.P.owner t) i).mp ht
    have hm : u ∈ A.presented.P.original.rowKernel (x.P.owner t) := hrow.ge hi
    exact (hv t ht).symm.trans ((A.presented.P.fixed_iff u t).mp (hm.2 t rfl))
  exact fun he t ht => he t (congrArg A.label ht)

theorem silent_uniform (i j : Fin k) (h : A.label i = A.label j)
    (g : A.Hull) (hg : A.read g = 1) : A.silent i g ↔ A.silent j g := by
  rw [A.silent_patch i g hg,A.silent_patch j g hg,h]

theorem isolated (i : Fin k) (g : A.Hull) (hg : A.read g = 1) :
    ∃ a, A.read a = 1 ∧ A.silent i (g*a⁻¹) ∧
      ∀ j, A.label j ≠ A.label i → A.silent j a := by
  let v : A.read.ker := ⟨g,hg⟩
  let w := A.E.P.patch (A.label i) v
  refine ⟨w.val,w.property,?_,?_⟩
  · have hp : A.E.P.patch (A.label i) (v*w⁻¹) = 1 := by
      rw [map_mul,map_inv,show A.E.P.patch (A.label i) w = w from
        A.E.P.patch_idempotent _ _,mul_inv_cancel]
    exact (A.silent_patch _ _ (v*w⁻¹).property).mpr hp
  intro j hj
  exact (A.silent_patch j _ w.property).mpr (A.E.P.patch_other _ _ (Ne.symm hj) v)

end GI.Faithful.Linked.Presented.Side
