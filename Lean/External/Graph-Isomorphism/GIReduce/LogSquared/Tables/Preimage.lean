module

public import GIReduce.LogSquared.Tables.Group
public import GITheory.Group.Services.Search.Piece
public import GIReduce.Bound.Ordinary.Quotient

@[expose] public section

/-!
# Complete preimages in the restricted wreath group

Attach subgroup membership only after adding the independent kernel
generators. Both lists keep their original order, including repeats.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables

variable {G L : Type} [Group G] [Group L] {q d k s : ℕ}
    (W : Subgroup (Equiv.Perm (Fin q)))
    (μ : G →* L) (rels : List G) (hr : listGroup rels = μ.ker)

def Inside (a : GeneratorCoset (Wreath G (Fin q))) : Prop :=
  listGroup a.generators ≤ outerGroup G W ∧ a.rep.outer ∈ W

def relations := Service.liftList (outerGroup G W) (Wreath.kerGenerators q rels)
  ((Wreath.kerGenerators_exact q rels μ hr).le.trans (ker_le W μ))

theorem relations_eq : listGroup (relations W μ rels hr) = (collapse W μ).ker := by
  rw [relations,Service.liftList_eq,Wreath.kerGenerators_exact q rels μ hr,collapse_ker]
  rfl

variable (a : GeneratorCoset (Wreath G (Fin q))) (ha : Inside W a)

def liftCoset : GeneratorCoset (outerGroup G W) :=
  ⟨Service.liftList _ a.generators ha.1 ++ relations W μ rels hr,⟨a.rep,ha.2⟩⟩

theorem full :
    (collapse W μ).ker ≤ listGroup (liftCoset W μ rels hr a ha).generators := by
  rw [liftCoset,listGroup_append,relations_eq]
  exact le_sup_right

theorem lift_project :
    ((liftCoset W μ rels hr a ha).project (outerGroup G W).subtype).solutions =
      Wreath.map (Fin q) μ ⁻¹' (a.project (Wreath.map (Fin q) μ)).solutions := by
  rw [GeneratorCoset.solutions,GeneratorCoset.solutions]
  simp only [GeneratorCoset.project,liftCoset,List.map_append,relations,Service.liftList_map,
    listGroup_append,Wreath.kerGenerators_exact q rels μ hr,listGroup_map,lift_coset,
    Subgroup.comap_map_eq]
  rfl

variable (b : GeneratorCoset (Wreath G (Fin q))) (hb : Inside W b)

theorem unpack (z : Answer (outerGroup G W))
    (h : (GeneratorCoset.interpret z).solutions =
      (liftCoset W μ rels hr a ha).solutions ∩ (liftCoset W μ rels hr b hb).solutions) :
    (GeneratorCoset.interpret (z.map (GeneratorCoset.project (outerGroup G W).subtype))).solutions =
      Wreath.map (Fin q) μ ⁻¹' ((a.project (Wreath.map (Fin q) μ)).solutions ∩
        (b.project (Wreath.map (Fin q) μ)).solutions) := by
  have he : (GeneratorCoset.interpret
      (z.map (GeneratorCoset.project (outerGroup G W).subtype))).solutions =
      (outerGroup G W).subtype '' (GeneratorCoset.interpret z).solutions := by
    cases z with
    | none => exact (Set.image_empty _).symm
    | some x => exact GeneratorCoset.project_correct _ _
  rw [he,h,Set.image_inter (outerGroup G W).subtype_injective,Set.preimage_inter,
    ← lift_project W μ rels hr a ha,← lift_project W μ rels hr b hb,
    GeneratorCoset.project_correct,GeneratorCoset.project_correct]

end GI.LogSquared.Star
