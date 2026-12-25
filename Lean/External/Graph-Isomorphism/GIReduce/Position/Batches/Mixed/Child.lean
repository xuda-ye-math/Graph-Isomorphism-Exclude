module

public import GIReduce.Position.Batches.Mixed.Allowed

@[expose] public section

/-!
# Child correctness on the smaller layout

Restriction gives a section of the original position image. An exact
solution in the smaller layout is exactly the required restricted
answer on the complement, with no conversion of the actual group.
Compress the answer on the faithful domain before returning it.
-/

namespace GI.Position.Batches.Mixed

open Tables GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module BudgetTest

variable {G X L P : Type} {ι F V C : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group L] [Field F] [AddCommGroup V] [Module F V] [Ring C]
  [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {A : Layout G X ι} {η : L →* A.ambient} {t : ℕ} (R : Presentation A η P t)
  (p : Roster ((subsets A.action).comap η)) (D : Context F A.ambient V C)
  (x : V) (i : p.Index)

theorem child_section :
    IsSection (A.outer η).range ((A.shrink (p.atRow i)).outer (A.childMap η p i)).range := by
  refine (A.row_section η p i).trans ?_
  apply image_section _ _ (MonoidHom.id _) (MonoidHom.id _) Function.surjective_id
  intro g hg
  have he : g.val.val.val.outer = 1 := MonoidHom.mem_ker.mp hg
  apply MonoidHom.mem_ker.mpr
  ext u
  change g.val.val.val.outer u.val = u.val
  rw [he]
  rfl

theorem smaller_exact (q : VectorQuestion p D x i) :
    mixedSet ((smaller p D x i q).action.comap (A.childMap η p i)) q.B q.source q.target =
      A.projection η p i ⁻¹' q.solutions := by
  ext g
  change (∃ a, q.D.move ((A.retainedEquiv (p.atRow i)).symm (A.childMap η p i g)) a
    q.source = q.target) ↔ _
  rw [A.childMap_apply]
  rfl

namespace Presentation

variable [Fintype P] [DecidableEq P] [DecidableEq G]

def shorten (a : Option (GeneratorCoset L)) :=
  let := R.actualEq
  let d := R.domain.restrict η R.injective
  a.map fun z => GeneratorCoset.mk
    (compressWith (Sift.fastMember d.action d.points) z.generators) z.rep

theorem shorten_exact (a : Option (GeneratorCoset L)) : answers (R.shorten a) = answers a := by
  cases a with
  | none => rfl
  | some z =>
    let := R.actualEq
    let d := R.domain.restrict η R.injective
    exact congrArg (fun K => RightSet K z.rep)
      (Sift.fastCompress_correct _ d.injective _ d.complete z.generators).1

theorem shorten_short (a : Option (GeneratorCoset L)) : Short (R.shorten a) := by
  let := R.actualEq
  let d := R.domain.restrict η R.injective
  let : Finite L := Finite.of_injective d.action.toPerm d.injective
  intro c hc
  obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp hc
  exact (compressWith_order (Sift.fastMember_correct d.action d.injective d.points d.complete)
    z.generators).trans (Subgroup.card_le_card_group _)

variable [Finite L] (q : VectorQuestion p D x i)
  (a : Option (GeneratorCoset (A.retainedGroup η p i)))

def childReply (h : answers a =
    mixedSet ((smaller p D x i q).action.comap (A.childMap η p i)) q.B q.source q.target) :
    Child.Over (A.projection η p i) q where
  answer := (R.child p i).shorten a
  sound := ((R.child p i).shorten_exact a).trans (h.trans (smaller_exact p D x i q))
  short := (R.child p i).shorten_short a

end Presentation
end GI.Position.Batches.Mixed
