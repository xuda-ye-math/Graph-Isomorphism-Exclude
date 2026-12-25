module

public import GIReduce.Bound.Ordinary.Matching.Return
public import GITheory.Group.Sift.Rebuild
public import GITheory.Group.Sift

@[expose] public section

/-!
# Bounding the returned generator list

Any table answer is truncated before lifting. After adjoining the
whole restricted kernel, compression in the original faithful cover
bounds the output independently of the top degree.
-/

namespace GI.Faithful.Ordinary.Matching.Problem

open GI.Tables

variable {G : Type} [Group G] {d m s n : ℕ} (x : Problem d m s n G)

theorem pull_length (a : Answer x.Q) {z : GeneratorCoset G} (hz : x.pull a = some z) :
    z.generators.length ≤ s^2 + (x.coset.generators.length + (s+m)*(m+s)) := by
  cases a with
  | none => contradiction
  | some u =>
    simp only [pull,truncate,expand,translate,Lifts.pullAnswer,Option.map_some,
      Option.some.injEq] at hz
    subst z
    simp only [Lifts.pull,GeneratorCoset.project,List.length_append,
      List.length_map,List.length_take]
    exact Nat.add_le_add (min_le_left _ _) (Lifts.kernelList_length _ _ x.faithful _ _)

variable [DecidableEq G]

def test := Sift.fastMember (RightAction.ofPerm x.cover) (List.finRange m)

theorem test_spec : MembershipSpec x.test := by
  apply Sift.fastMember_correct _ _ _ List.mem_finRange
  rw [RightAction.toPerm_ofPerm]
  exact x.faithful

def restore (a : Answer x.Q) : Answer G :=
  (x.pull a).map fun z => ⟨compressWith x.test z.generators,z.rep⟩

theorem restore_eq (a : Answer x.Q) :
    (GeneratorCoset.interpret (x.restore a)).solutions =
    (GeneratorCoset.interpret (x.pull a)).solutions := by
  rw [restore]
  cases x.pull a with
  | none => rfl
  | some z =>
    change RightSet (listGroup (compressWith x.test z.generators)) z.rep =
      RightSet (listGroup z.generators) z.rep
    rw [listGroup_compressWith x.test_spec]

theorem restore_exact (a : Answer x.Q) (ha : x.table.Good s a) (hu : x.Uniform) (g : G) :
    g ∈ (GeneratorCoset.interpret (x.restore a)).solutions ↔
    g ∈ x.coset.solutions ∧ x.MatchesAt g := by
  rw [x.restore_eq]
  exact x.complete a ha hu g

theorem restore_length (a : Answer x.Q) {z : GeneratorCoset G}
    (hz : x.restore a = some z) : z.generators.length ≤ m^2 := by
  have : Finite G := Finite.of_injective x.cover x.faithful
  obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp hz
  have h := compressWith_length x.cover x.faithful x.test_spec u.generators
  rwa [Nat.card_fin,← sq] at h

end GI.Faithful.Ordinary.Matching.Problem
