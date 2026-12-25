module

public import GIReduce.Algebra.Finite.Selection.Blocks

@[expose] public section

/-!
# Testing a normal subgroup with commuting image

Conjugation by the whole group preserves the subgroup algebra. The
computed tests either return a recursive decision or prove the algebra
is a domain, which is the scalar input needed by the group search.
-/

namespace GI.FiniteAlgebra.Dispatch.Frame

open Module Solvable
open scoped IsMulCommutative

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] (N : Frame p P)

def algebra (A : Subgroup N.G) := (N.action.comap A.subtype).operators

theorem algebra_mem {A : Subgroup N.G} {g : N.G} (hg : g ∈ A) :
    N.action.act g ∈ N.algebra A := (N.action.comap A.subtype).act_mem ⟨g,hg⟩

theorem algebra_normal (A : Subgroup N.G) [A.Normal] : N.action.Normalizes (N.algebra A) := by
  apply N.action.normalizes_adjoin
  rintro g _ ⟨k,rfl⟩
  have he : g⁻¹ * k.val * g ∈ A := by
    simpa only [inv_inv] using (inferInstance : A.Normal).conj_mem k.val k.property g⁻¹
  exact ⟨⟨_,he⟩,(N.action.onEnd_act g k.val).symm⟩

theorem algebra_commutes {A : Subgroup N.G} (ha : N.action.Commuting A) :
    IsMulCommutative (N.algebra A) :=
  Algebra.isMulCommutative_adjoin (ZMod p) (by
    rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩ _
    exact ha g.val g.property h.val h.property)

theorem finite_algebra (A : Subgroup N.G) : Finite (N.algebra A) :=
  Module.finite_of_finite (ZMod p)

def algebraData (s : List N.G) : Coordinates (ZMod p) (N.algebra (listGroup s)) :=
  let M := N.restrict s
  M.action.opCoordinates M.gens M.coords M.generated

variable [DecidableEq P]

def inspectWith {α : Type*} (hn : 0 < N.dimension) (s : List N.G) [(listGroup s).Normal]
    (ha : N.action.Commuting (listGroup s))
    (stop : N.Decision → α) (next : IsDomain (N.algebra (listGroup s)) → α) : α := by
  let A := listGroup s
  let B := N.algebra A
  let d := N.algebraData s
  let _ := d.decEq
  have := N.dimension_pos_iff.mp hn
  have := N.algebra_commutes ha
  have := N.finite_algebra A
  have hh := N.algebra_normal A
  by_cases h : reducedTest d
  · have := (reducedTest_iff d).mp h
    let _ := labelType d
    by_cases hm : Fintype.card (Label B) ≤ 1
    · have := Fintype.card_le_one_iff_subsingleton.mp hm
      exact next domain_of_unique
    · have := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_not_ge hm)
      let b := (labels d).head (labels_nonempty _ (labels_full d) (lt_of_not_ge hm))
      by_cases ht : N.transitiveTest hh b (labels d)
      · exact stop <| N.blockChoice hh _ (labels_full d)
          ((N.transitiveTest_iff hh b _ (labels_full d)).mp ht)
      · exact stop <| .cut (N.orbitCut hh b (fun h => ht
          ((N.transitiveTest_iff hh b _ (labels_full d)).mpr h)))
  · exact stop <| .cut (N.nilCut d hn hh h)

def inspect (hn : 0 < N.dimension) (s : List N.G) [(listGroup s).Normal]
    (ha : N.action.Commuting (listGroup s))
    (next : IsDomain (N.algebra (listGroup s)) → N.Decision) : N.Decision :=
  N.inspectWith hn s ha id next

end GI.FiniteAlgebra.Dispatch.Frame
