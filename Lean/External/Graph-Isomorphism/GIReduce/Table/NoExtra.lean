module

public import GIReduce.Table.Question

@[expose] public section

/-!
# Sending a request on the original base

The common question format allows an auxiliary permutation factor.
A zero-point factor with no generators encodes a question over G alone.
Each group element is sent once. Projection of the returned lists is exact
since the inclusion of G has a left inverse.
-/

namespace GI.Tables

open GI.Faithful GI.Bound

def noExtra (d : ℕ) : LocalBase d where
  degree := 0
  group := ⊤
  classBound := (GammaHat.perm (d := d) (X := Fin 0) (by simp)).subgroup _
  gens := []
  generated := by
    apply top_unique
    intro x _
    rw [Subsingleton.elim x 1]
    exact Subgroup.one_mem _

namespace WreathRequest

variable {G : Type} [Group G] {d s : ℕ} (w : WreathRequest d G)

def includeBase := Wreath.map (Fin w.q) (MonoidHom.inl G (noExtra d).group)

def firstBase := Wreath.map (Fin w.q) (MonoidHom.fst G (noExtra d).group)

theorem base_inverse : Function.LeftInverse w.firstBase w.includeBase := fun _ => rfl

def overBase : Question d G where
  extra := noExtra d
  problem := ⟨w.q, w.positive, w.short, w.left.project w.includeBase,
    w.right.project w.includeBase⟩

theorem allowed (b : Monomial) (N : ℕ) : w.overBase.Allowed b N := Nat.zero_le _

def projectAnswer (a : w.overBase.Reply) : w.Reply := a.map (GeneratorCoset.project w.firstBase)

theorem project_good (a : w.overBase.Reply) (ha : w.overBase.Good s a) :
    w.Good (s := s) (w.projectAnswer a) := by
  constructor
  · have he : (GeneratorCoset.interpret a).solutions =
        (w.left.project w.includeBase).solutions ∩ (w.right.project w.includeBase).solutions := ha.1
    rw [GeneratorCoset.project_correct, GeneratorCoset.project_correct,
      ← Set.image_inter w.base_inverse.injective] at he
    exact (projected_solutions w.firstBase a).trans
      ((congrArg (Set.image w.firstBase) he).trans (w.base_inverse.image_image _))
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [GeneratorCoset.project, List.length_map]
    exact ha.2 c hc

theorem overBase_gens (R : Numbered d s G) :
    (addAuxiliary R w.overBase.extra).gens.length = R.gens.length := by
  rw [w.overBase.base_once]
  rfl

end WreathRequest

end GI.Tables
