module

public import GIReduce.Bound.Ordinary.Elementary.Build
public import GIReduce.Bound.Ordinary.Layers.Vector

@[expose] public section

/-!
# A single ordinary pair as an affine question

For one wreath position the full pair subgroup fixes that position.
Compression can therefore go straight to the affine equation. The two
permutation domains are never enlarged, regardless of the layer width.
-/

namespace GI.Faithful.Ordinary.Elementary

open GI.Faithful.Layer GI.Position.Equalizer GI.FiniteAlgebra.Transport
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J}

structure Entry (B U : Slice (j.single hd).J) where
  above : j.cover.denominator ≤ B.group
  pair : GeneratorCoset ((j.single hd).Source × (j.single hd).Source)
  agree : (j.single hd).agrees U pair
  short : 2^pair.generators.length ≤ Nat.card ((j.single hd).Source × (j.single hd).Source)

namespace Entry

def make (hb : j.cover.denominator ≤ B.group)
    (a : GeneratorCoset ((j.single hd).Source × (j.single hd).Source))
    (ha : (j.single hd).agrees U a) : Entry B U where
  above := hb
  pair := compact (j.single hd).pairDomain.member a
  agree := fun y hy => ha y ((compact_exact _ (j.single hd).pairDomain.member_iff a).le hy)
  short := compact_short _ (j.single hd).pairDomain.member_iff a

variable (e : Entry B U) [v : B.VectorLayer U]

abbrev position (j : Internal d) (hd : 5 ≤ d) : Fin (j.single hd).q := ⟨0,(j.single hd).positive⟩

theorem singleton : ({position j hd} : Finset (Fin (j.single hd).q)) = Finset.univ := by
  change ({0} : Finset (Fin 1)) = Finset.univ
  decide

theorem site :
    Site ((j.single hd).quotient B) (B.passage U v.strict.le) (position j hd) e.pair := by
  refine ⟨fun y hy => e.agree y hy,?_⟩
  rw [singleton]
  exact root_ready _ _

include e in
omit v in
theorem bounded : GammaHat d B.cover.denote := (B.enlarge e.above).classBound

local instance factorNormal : (B.factor U).Normal :=
  ChiefStep.section_normal (B := B.group) (U := U.group)

abbrev frame := Site.boundedFrame (j.single hd).pairDomain e.site (B.factor U) e.bounded
  (B.chart U)

abbrev job : Vector.Affine.Job e.frame :=
  Site.boundedJob (j.single hd).pairDomain e.site (B.factor U) e.bounded
    (B.kernel U v.strict.le) (B.chart U)

theorem size : e.frame.Bounds (j.single hd).measure := by
  let t := j.single hd
  have hs := B.chart_size U
  refine ⟨t.min_measure,B.characteristic_parameter U e.above,?_,?_,?_,?_⟩
  · rw [pair_card]
    exact t.affineInput_card
  · exact max_le (hs.1.trans t.affineInput_square) (hs.2.trans t.affineInput_square)
  · rw [frame,Site.bounded_points]
    exact t.affineInput_card
  · rw [frame,Site.bounded_gens]
    exact ((short_pair t.pairDomain e.short).trans t.affineInput_pair).trans
      (Nat.pow_le_pow_right ((by decide : 0 < 16).trans_le t.min_measure) (by decide))

theorem order : Nat.card e.frame.V = B.width U := (B.width_eq U v.strict.le).symm

theorem bits : e.frame.bits = Nat.clog 2 (B.width U) := by
  rw [e.frame.bits_eq,e.order]

end Entry
end GI.Faithful.Ordinary.Elementary
