module

public import GIReduce.Bound.Ordinary.Solver
public import GIReduce.Bound.Solvable.Terminal
public import GIReduce.Table.One.Pair

@[expose] public section

/-!
# Ordinary internal intersections on one wreath block

The original group and denominator are unchanged. A single block
gives access to the chain of affordable normal quotients and the
affine comparison algorithm without a small-index premise.
-/

namespace GI.Faithful.Internal

open GI.Tables

variable {d : ℕ} (j : Internal d)

def base : TopBase d where
  degree := j.degree
  cover := j.cover
  classBound := j.classBound
  cyclicLifts := []
  normal := by
    rw [List.map_nil,show listGroup ([] : List j.cover.denote) = ⊥ by simp [listGroup]]
    infer_instance
  cyclic := by
    rw [List.map_nil,show listGroup ([] : List j.cover.denote) = ⊥ by simp [listGroup]]
    infer_instance

def numbered : Numbered j.degree j.degree j.cover.group where
  action := j.cover.group.subtype
  injective := j.cover.group.subtype_injective
  gens := j.cover.generators
  generated := j.cover.generated
  classBound := (GammaHat.perm (by simp)).subgroup _

theorem fill (a : GeneratorCoset j.cover.group)
    (ha : j.cover.denominator ≤ listGroup a.generators) :
    (Wreath.map (Fin 1) j.cover.project).ker ≤
      listGroup (a.project (Pair.embed j.cover.group)).generators := by
  change _ ≤ listGroup (a.generators.map (Pair.embed _))
  rw [listGroup_map]
  intro z hz
  obtain ⟨hb,ho⟩ := (Wreath.map_kernel _ _).mp hz
  refine ⟨z.base 0,ha (j.cover.ker_project ▸ hb 0),?_⟩
  exact Wreath.ext (funext fun i => congrArg z.base (Subsingleton.elim 0 i)) ho.symm

variable (hd : 5 ≤ d)

def single (hd : 5 ≤ d) : TopQuestion d where
  J := j.base
  q := 1
  positive := le_rfl
  short := (by decide : 1 ≤ 5).trans hd
  left := j.left.project (Pair.embed _)
  right := j.right.project (Pair.embed _)
  left_full := j.fill _ j.left_full
  right_full := j.fill _ j.right_full

def recoverSingle (z : (j.single hd).Reply) : j.Reply :=
  shrink j.numbered (z.map (GeneratorCoset.project (Pair.base _)))

theorem recoverSingle_good (z : (j.single hd).Reply) (hz : (j.single hd).Exact z) :
    j.Good (j.recoverSingle hd z) := by
  have ht : (GeneratorCoset.interpret z).solutions =
      (j.left.project (Pair.embed _)).solutions ∩ (j.right.project (Pair.embed _)).solutions := hz
  rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct,
    ← Set.image_inter Pair.base_embed.injective] at ht
  exact ⟨(shrink_exact j.numbered _).trans ((projected_solutions (Pair.base _) _).trans
    ((congrArg (Set.image (Pair.base _)) ht).trans (Pair.base_embed.image_image _))),
    shrink_compact j.numbered _⟩

theorem header : j.degree + 1 ≤ j.measure ∧ j.cover.generators.length ≤ j.measure ∧
    j.cover.relations.length ≤ j.measure := by
  simp only [measure,payload,Payload.encode,Payload.bodyCodec,Payload.cosetCodec,
    Codec.pair,Codec.via,Codec.list,GeneratorCoset.project,List.length_append,List.length_map,
    Codec.nat_length]
  omega

theorem single_size : (j.single hd).measure ≤ j.measure^13 := by
  have hm := j.min_measure
  have hs := j.lists_le
  apply Size.intersection _ hm
  · exact j.header.1
  · exact (by decide : 1+1 ≤ 16).trans hm
  · rw [TopQuestion.packet,List.length_map]
    exact j.header.2.1
  · rw [TopQuestion.packet,List.length_map]
    exact j.header.2.2
  · exact Nat.zero_le _
  · simp only [TopQuestion.packet,Packet.rows,List.length_map,single,GeneratorCoset.project]
    exact (Nat.le_add_right _ _).trans (hs.trans (Nat.le_self_pow (by decide) _))
  · simp only [TopQuestion.packet,Packet.rows,List.length_map,single,GeneratorCoset.project]
    exact (Nat.le_add_left _ _).trans (hs.trans (Nat.le_self_pow (by decide) _))

end GI.Faithful.Internal
