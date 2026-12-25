module

public import GIReduce.Bound.Prime.Detection
public import GIReduce.Bound.Layers.Barrier

@[expose] public section

/-!
# Refining the normal search by scalar tests

Each node uses at most one ordinary splitting decision and one
polynomial list of scalar trials. A successful trial leads to the
lower subinterval. This keeps exactly the same bound on the number
of search nodes.
-/

namespace GI.Faithful.Layer

variable {d : ℕ} {J : TopBase d}

namespace Slice

variable (B U : Slice J)

structure Refined where
  node : B.Found U
  stable : B.splitAt node.upper = none

def Refined.pull {M : Slice J} (hu : M.group < U.group) (z : B.Refined M) :
    B.Refined U :=
  ⟨⟨z.node.upper,z.node.strict,z.node.small.trans hu.le,z.node.classified,z.node.visits+1,
    by have := z.node.bound; have := M.rank_mono U hu; omega⟩,z.stable⟩

def refine (U : Slice J) (h : B.group < U.group) : B.Refined U :=
  match B.decide U h with
  | .split M hl hu =>
    Refined.pull B U hu (refine M hl)
  | .accept he =>
    match hf : B.splitAt U with
    | none => ⟨⟨U,h,le_rfl,he,1,by have := B.rank_mono U h; omega⟩,hf⟩
    | some x =>
      let hp := B.split_strict U h.le hf
      Refined.pull B U hp.2 (refine (B.grow x) hp.1)
termination_by U.rank
decreasing_by
  · exact M.rank_mono U hu
  exact (B.grow x).rank_mono U (B.split_strict U h.le hf).2

end Slice

variable {cap : ℕ}

def Barrier.NoPrime (w : Barrier J cap) := (Slice.start J).NoPrime w.upper

structure Refined (cap : ℕ) (B : Slice J) where
  data : Plan cap B
  stable : ∀ h hn, (data.barrier h hn).NoPrime

def Refined.build (cap : ℕ) (hc : J.degree ≤ cap) (B : Slice J) : Refined cap B := by
  let T := Slice.full J
  letI := T.leTest B
  if he : T.group ≤ B.group then
    exact ⟨.done B (top_unique he),fun _ hn => False.elim (hn (top_unique he))⟩
  else
    let z := B.refine T (lt_of_le_not_ge le_top he)
    if hw : B.width z.node.upper ≤ cap then
      let next := Refined.build cap hc z.node.upper
      exact ⟨.step B z.node hw next.data,fun h hn => next.stable h hn⟩
    else
      exact ⟨.stop B z.node (lt_of_not_ge hw),fun _ _ =>
        B.noPrime_of_large _ z.node.strict.le z.stable (lt_of_le_of_lt hc (lt_of_not_ge hw))⟩
termination_by J.degree^2 - B.rank
decreasing_by
  change J.degree^2 - z.node.upper.rank < J.degree^2 - B.rank
  have := B.rank_mono z.node.upper z.node.strict
  have := z.node.upper.rank_bound
  omega

end GI.Faithful.Layer
