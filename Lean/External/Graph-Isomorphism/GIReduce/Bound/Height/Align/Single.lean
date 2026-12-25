module

public import GIReduce.Bound.Height.Align.Early
public import GIReduce.Bound.Ordinary.Perfect.Valid

@[expose] public section

/-!
# Adapting the residual pair to the elementary discrepancy algorithm

A one-block wreath copy sends both original cosets and the correlated
answer through the same embedding. No new comparison has occurred,
so the initial visit counter is zero.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Faithful.Layer GI.Faithful.Linked GI.Tables

private theorem paired_singleton {G H : Type} [Group G] [Group H] (p : G →* H)
    (X Y : Set G) :
    ((Pair.embed G).prodMap (Pair.embed G)) '' pairedSet p X Y =
      pairedSet (Wreath.map (Fin 1) p) (Pair.embed G '' X) (Pair.embed G '' Y) := by
  ext u
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy,he⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,congrArg (Pair.embed H) he⟩
  rcases u with ⟨a,b⟩
  change (a ∈ Pair.embed G '' X ∧ b ∈ Pair.embed G '' Y ∧
    Wreath.map (Fin 1) p a = Wreath.map (Fin 1) p b) → _
  rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,he⟩
  exact ⟨(x,y),⟨hx,hy,congrArg (Pair.base H) he⟩,rfl⟩

variable {d : ℕ} (j : Internal d) (hd : 5 ≤ d) (a : PairedAnswer j)

def singlePairs : (j.single hd).Pairs :=
  ⟨a.map (GeneratorCoset.project ((Pair.embed _).prodMap (Pair.embed _))),0⟩

theorem singlePairs_valid (R : Slice j.base)
    (ha : values a = pairedSet R.pairMap j.left.solutions j.right.solutions) :
    (j.single hd).Valid R (singlePairs j hd a) := by
  have he : values (singlePairs j hd a).answer =
      pairedSet (Wreath.map (Fin 1) R.pairMap)
        (j.left.project (Pair.embed _)).solutions (j.right.project (Pair.embed _)).solutions := by
    have hp := projected_solutions
      ((Pair.embed j.cover.group).prodMap (Pair.embed j.cover.group)) a
    rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct]
    exact hp.trans ((congrArg _ ha).trans (paired_singleton R.pairMap _ _))
  exact fun y => Set.ext_iff.mp he y

theorem singlePairs_short (ha : Tables.Compact (j.degree+j.degree) a) :
    (j.single hd).ShortList (singlePairs j hd a) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
  change (y.generators.map ((Pair.embed (j.single hd).J.cover.group).prodMap
    (Pair.embed (j.single hd).J.cover.group))).length ≤ _
  rw [List.length_map]
  apply (ha y hy).trans
  apply le_trans _ (j.single hd).step_cap
  apply Nat.pow_le_pow_left
  change j.degree+j.degree ≤ 4*(1+1*j.degree)
  omega

theorem singlePairs_visits : (singlePairs j hd a).visits = 0 := rfl

end GI.Faithful.Ordinary.Frame
