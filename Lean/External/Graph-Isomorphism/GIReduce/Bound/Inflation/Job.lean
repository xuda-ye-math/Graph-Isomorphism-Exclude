module

public import GIReduce.Bound.Inflation.Elementary

@[expose] public section

/-!
# The affine image problem at a matched position

The stabilizer used for the affine call is a subgroup of the original
pair group. Its linear action factors through the current top quotient.
The answer is translated back into the paired coset before moving to
another position.
-/

namespace GI.Faithful.Layer.Site

open GI.Position GI.Position.Equalizer GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open scoped IsMulCommutative

variable {G H S : Type} [Group G] [Group H] [Group S] {q n d : ℕ}
    {w : S →* Wreath G (Fin q)} {f : G →* H} {i : Fin q}
    {a : GeneratorCoset (S × S)}
    [DecidableEq S] (D : Service.Domain (S × S) (Pair n))
    (e : Site w f i a) (M : Subgroup G) [M.Normal] [Finite M] [IsMulCommutative M]
    (hg : GammaHat d G) (hk : f.ker = M) {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) (Additive M)] (c : Coordinates (ZMod p) (Additive M))

def boundedFrame : Vector.Affine.Frame p (Pair n) d where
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
  bounded := by
    rw [conjugate_left,MonoidHom.range_comp]
    exact GammaHat.of_surjective _ ((GI.Affine.representation M p).subgroupMap_surjective e.left.range)
      (hg.subgroup _)

def boundedJob : Vector.Affine.Job (boundedFrame D e M hg c) where
  f := e.lhs M hk
  target := e.rhs M hk
  cocycle := offset_cocycle M e.left e.right (e.linear M hk) p

theorem boundedJob_exact :
    (boundedJob D e M hg hk c).solutions =
      {g : listGroup a.generators | agrees w {i} (g.val * a.rep)} :=
  Set.ext (e.exact M hk)

variable (r : (boundedJob D e M hg hk c).Reply)

def shift : Option (GeneratorCoset (S × S)) :=
  Dispatch.Result.shift (listGroup a.generators).subtype a.rep r.answer

theorem shift_exact : answers (shift D e M hg hk c r) = constrained w {i} a := by
  erw [shift,Dispatch.Result.shift_exact,r.correct,boundedJob_exact]
  refine (Dispatch.Result.shifted_hits (listGroup a.generators) a.rep {g | agrees w {i} g}).trans ?_
  ext g
  exact and_comm

theorem shift_length {b : GeneratorCoset (S × S)} (hb : shift D e M hg hk c r = some b) :
    b.generators.length ≤ (2*n)^2 := by
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hb
  have hl := r.short z hz
  rw [Nat.card_eq_fintype_card,pair_card,← two_mul,← sq] at hl
  rw [List.length_map]
  exact hl

theorem bounded_gens : (boundedFrame D e M hg c).gens.length = a.generators.length := by
  simp only [boundedFrame,asMembers,List.length_map,List.length_attach]

theorem bounded_points : (boundedFrame D e M hg c).points.length = n+n := by
  change D.points.length = _
  rw [D.length,pair_card]

end GI.Faithful.Layer.Site
