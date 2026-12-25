module

public import GITheory.Bound.Solvable.Action
public import GIReduce.Bound.Solvable.Paired
public import GIReduce.Algebra.Finite.Selection.Run
public import GIReduce.Algebra.Finite.Affine.Transport

@[expose] public section

/-!
# Effective affine transport on one matched position

The action of the full local group on the elementary layer need only
have solvable image. The affine solver runs on a subgroup of the
original pair of permutation groups. Shifting its answer therefore
restores the representative and all invisible kernel elements.
-/

namespace GI.Faithful.Layer

open GI.Position GI.Position.Equalizer GI.FiniteAlgebra GI.FiniteAlgebra.Dispatch
open GI.FiniteAlgebra.Transport
open scoped IsMulCommutative

variable {G H S : Type} [Group G] [Group H] [Group S] {q n : ℕ}
    {w : S →* Wreath G (Fin q)} {f : G →* H} {i : Fin q}
    {a : GeneratorCoset (S × S)}

namespace Site

variable [DecidableEq S] (D : Service.Domain (S × S) (Pair n))
    (e : Site w f i a) (M : Subgroup G) [M.Normal] [Finite M] [IsMulCommutative M]
    (hs : SolvableAction M) (hk : f.ker = M) {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) (Additive M)] (c : Coordinates (ZMod p) (Additive M))

def frame : Frame p (Pair n) where
  G := listGroup a.generators
  V := Additive M
  π := (D.restrict (listGroup a.generators)).ρ
  faithful := (D.restrict (listGroup a.generators)).faithful
  points := D.points
  full := D.covers
  gens := asMembers _ a.generators rfl
  generated := asMembers_generated _ _ _
  action := conjugate M e.left p
  coords := c
  solvable := by
    rw [conjugate_left]
    apply solvable_range_via (conjugation M) e.left _ hs
    intro g h
    exact (congrArg (GI.Affine.automorphisms M p) h).trans (map_one _)

def job : Dispatch.Affine (frame D e M hs c) where
  f := e.lhs M hk
  target := e.rhs M hk
  cocycle := offset_cocycle M e.left e.right (e.linear M hk) p

theorem job_exact :
    (job D e M hs hk c).solutions =
      {g : listGroup a.generators | agrees w {i} (g.val * a.rep)} :=
  Set.ext (e.exact M hk)

def answer : Option (GeneratorCoset (S × S)) :=
  Result.shift (listGroup a.generators).subtype a.rep
    ((job D e M hs hk c).solve (effective p (Pair n))).answer

theorem answer_exact : answers (answer D e M hs hk c) = constrained w {i} a := by
  erw [answer,Result.shift_exact,Result.correct,job_exact]
  have hh := Result.shifted_hits (listGroup a.generators) a.rep {g | agrees w {i} g}
  refine hh.trans ?_
  ext g
  exact and_comm

theorem gens : (frame D e M hs c).gens.length = a.generators.length := by
  simp only [frame,asMembers,List.length_map,List.length_attach]

theorem roster : (frame D e M hs c).points.length = n+n := by
  change D.points.length = _
  rw [D.length,pair_card]

end Site
end GI.Faithful.Layer
