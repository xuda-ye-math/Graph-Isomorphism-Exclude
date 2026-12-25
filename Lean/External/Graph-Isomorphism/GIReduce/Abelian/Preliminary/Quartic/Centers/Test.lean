module

public import GIReduce.Abelian.Preliminary.Quartic.Paired.Lists
public import GIReduce.Abelian.Preliminary.Stage

@[expose] public section

/-!
# Equality on an aligned pair coset

Lift a simultaneous list and representative to the two-block cover.
The second side asks for equality of denotations. In particular, every
diagonal cut can be used for this request, regardless of the first side.
-/

namespace GI.Abelian.Preliminary.Centers

open GI.Faithful GI.FiniteAlgebra.Transport Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    (q : H →* G) (Z : Subgroup G) [Z.Normal]
    {Q : Subgroup (Perm t)} {I : Type} (C : Cover.Chart H Q I n)
    (W : List H) (hw : listGroup W = Z.comap q)
    (B : List H) (p : GeneratorCoset (H × H))

def test : Test (Paired.carrier q Z) :=
  ⟨⟨Paired.pack q Z C W hw p.generators,Paired.enter q Z C W hw p.rep⟩,
    ⟨Paired.relations q Z C W hw B,1⟩⟩

theorem read_left (ha : Stage.Aligned q Z p) :
    Paired.read q Z '' (test q Z C W hw B p).left.solutions = p.solutions := by
  have hr : p.rep ∈ pairs q Z :=
    (mem_pairs q Z _).mpr (ha p.rep (mem_rightSet_self _ _))
  have hg : listGroup p.generators ≤ pairs q Z := by
    intro x hx
    apply ((pairs q Z).mul_mem_cancel_right hr).mp
    exact (mem_pairs q Z _).mpr (ha _ ((mul_mem_rightSet _ _ _).mpr hx))
  rw [← GeneratorCoset.project_correct]
  simp only [test,GeneratorCoset.project,Paired.read_pack q Z C W hw _ hg,
    Paired.read_enter q Z C W hw _ hr]

variable (hi : listGroup C.invisible = q.ker) (hb : listGroup B = ⊤)
include hi hb

theorem read_right :
    (test q Z C W hw B p).right.solutions =
      Paired.read q Z ⁻¹' (equalPairs q q : Set (H × H)) := by
  ext x
  rw [test,GeneratorCoset.solutions,mem_rightSet]
  simp only [inv_one,mul_one,Paired.relation_eq q Z C W hw B hi hb]
  rfl

theorem diagonal_le (N : List H) :
    listGroup (Paired.relations q Z C W hw N) ≤
      listGroup (test q Z C W hw B p).right.generators := by
  change _ ≤ listGroup (Paired.relations q Z C W hw B)
  rw [Paired.relations_eq q Z C W hw N hi,Paired.relation_eq q Z C W hw B hi hb]
  exact Subgroup.comap_mono inf_le_right

theorem decode (a : Option (GeneratorCoset (Paired.carrier q Z)))
    (good : (test q Z C W hw B p).Correct a) (ha : Stage.Aligned q Z p) :
    answers (a.map (GeneratorCoset.project (Paired.read q Z))) =
      p.solutions ∩ (equalPairs q q : Set (H × H)) := by
  have he : answers (a.map (GeneratorCoset.project (Paired.read q Z))) =
      Paired.read q Z '' answers a := by
    cases a with
    | none => exact (Set.image_empty _).symm
    | some b => exact b.project_correct _
  rw [he,good,Test.target,read_right q Z C W hw B p hi hb,
    Set.image_inter_preimage,read_left q Z C W hw B p ha]

end GI.Abelian.Preliminary.Centers
