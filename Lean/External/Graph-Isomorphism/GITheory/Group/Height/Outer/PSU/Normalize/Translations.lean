module

public import GITheory.Group.Height.Outer.PSU.Levi.Core

@[expose] public section

/-!
# Invariance of translations under root-preserving automorphisms

The root and its normalizer are intrinsic. The image of their
normal p-core is another normal p-subgroup in that normalizer,
hence is the same subgroup by equality of orders.
-/

namespace GI.Height.OuterBudget.Unitary

open Subgroup Levi

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T] [Finite F]
    [Nonempty ι] [IsSimpleGroup T] [Group.IsPerfect T]

theorem translations_preserved (q : SU ι F →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ center (SU ι F)) {z : F} (hz : star z ≠ z) (a : MulAut T)
    (ha : (root q).map a.toMonoidHom = root q) :
    (translations q).map a.toMonoidHom = translations q := by
  let _ : Finite (SU ι F) := Finite.of_injective (fun g : SU ι F => g.val.toFun)
    (fun _ _ he => Subtype.ext (LinearEquiv.ext (congrFun he)))
  let _ : Finite T := Finite.of_surjective q hq
  have he : (normalizer (root q : Set T)).map a.toMonoidHom = normalizer (root q : Set T) := by
    rw [map_equiv_normalizer_eq, ha]
  have hs : (translations q).map a.toMonoidHom ≤ normalizer (root q : Set T) :=
    (map_mono (translations_le q)).trans he.le
  have hn : normalizer (root q : Set T) ≤
      normalizer ((translations q).map a.toMonoidHom : Set T) := by
    rw [← map_equiv_normalizer_eq]
    exact he.ge.trans (map_mono (normal_translations q hq hk hz))
  have hp := (translations_isPGroup (p := ringChar F) q).map a.toMonoidHom
  apply Subgroup.eq_of_le_of_card_ge (pcore q _ hq hk hz hs hn hp)
  rw [card_map_of_injective (show Function.Injective a.toMonoidHom from a.injective)]

end GI.Height.OuterBudget.Unitary
