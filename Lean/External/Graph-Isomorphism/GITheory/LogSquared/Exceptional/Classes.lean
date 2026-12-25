module

public import GITheory.LogSquared.Exceptional.Signed

@[expose] public section

/-!
# Solvability from an invariant partition into classes of size at most four
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

universe v
variable {A : Type*} {I : Type v} [Group A] (f : A →* Equiv.Perm I)
    (c : I → ℕ) (hi : ∀ a i, c (f a i) = c i)
include hi

def partAction (k : ℕ) : A →* Equiv.Perm {i // c i = k} :=
  MonoidHom.mk' (fun a => (f a).subtypeEquiv (fun i => by rw [hi]))
    (fun a b => Equiv.ext fun i => Subtype.ext (by
      change f (a*b) i = f a (f b i)
      rw [map_mul,Equiv.Perm.mul_apply]))

theorem of_classes [Finite A] [Finite I] (hc : ∀ i, Nat.card {j // c j = c i} ≤ 4)
    (hk : Group.IsSolvable f.ker) : Group.IsSolvable A := by
  classical
  apply Group.isSolvable_iff_commutator_lt.mpr
  intro L hl
  apply lt_of_le_of_ne (commutator_le_self L)
  intro he
  have kill {Y : Type v} [Group Y] [Group.IsSolvable Y] (q : A →* Y) : L ≤ q.ker := by
    apply (Subgroup.map_eq_bot_iff _).mp
    by_contra hn
    have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hn
    exact hlt.ne (by rw [← map_commutator,he])
  have sub : L ≤ f.ker := by
    intro a ha
    apply MonoidHom.mem_ker.mpr
    apply Equiv.ext
    intro i
    have : Group.IsSolvable (Equiv.Perm {j // c j = c i}) := Equiv.Perm.isSolvable (hc i)
    have eq := MonoidHom.mem_ker.mp (kill (partAction f c hi (c i)) ha)
    exact congrArg Subtype.val (DFunLike.congr_fun eq ⟨i,rfl⟩)
  let P := L.subgroupOf f.ker
  have hp : P.map f.ker.subtype = L := by rw [subgroupOf_map_subtype,inf_of_le_left sub]
  have hn : P ≠ ⊥ := fun e => hl (by rw [← hp,e,Subgroup.map_bot])
  apply (Group.IsSolvable.commutator_lt_of_ne_bot hn).ne
  apply map_injective f.ker.subtype_injective
  rw [map_commutator,hp,he]

end GI.LogSquared.Exceptional
end

