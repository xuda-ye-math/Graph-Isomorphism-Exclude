module

public import GIReduce.Bound.Inflation.Action

@[expose] public section

/-!
# Recognition with distinct permutation and composition degrees

The simple quotient is presented by permutations on the original
domain and its kernel generators. The three-cycle routine uses d as
the natural degree bound. It runs only for a factor above the
threshold for numbering all elements, so its nine-letter requirement
is met. The action is computed without a supplied identification.
-/

namespace GI.Faithful.Layer.PerfectStep

open GI.Simple GI.Tables.Fixed GI.Tables.Fixed.Joint GI.Tables.Fixed.Recognition

variable {d a : ℕ} {J : TopBase d} {B U : Slice J} (w : PerfectStep B U)
    (v : w.context.Seed) (hd : 5 ≤ d) (bound : ExceptionalOrder.{0} d a)

def presentation (h : (Scales.mk d).P ^ sparseExponent a 0 < v.order) :
    Presentation J.degree d v.K v.T where
  domain := w.context.domain.restrict v.K
  project := w.context.project.subgroupMap v.K
  onto := w.context.project.subgroupMap_surjective v.K
  gens := v.groupGens
  generated := Tables.inside_generates _ _ _
  short := by
    simp only [Section.Seed.groupGens,Tables.inside,List.length_map,List.length_attach]
    exact v.short
  low := v.groupLow
  kernel := v.groupLow_exact
  short_low := by
    simp only [Section.Seed.groupLow,Tables.inside,List.length_map,List.length_attach]
    exact w.context.short_relations
  order := v.order
  exact_order := v.exact_order
  model := by
    obtain ⟨n,hn,⟨f⟩⟩ := w.large_alternating v bound h
    exact ⟨n,w.large_nine v h f,w.letter_bound v hd hn f,⟨f⟩⟩

def identify : Action w a × ℕ :=
  if hs : v.order ≤ (Scales.mk d).P ^ sparseExponent a 0 then
    (w.numbered v hs,0)
  else
    let y := w.presentation v hd bound (Nat.lt_of_not_ge hs)
    let r := y.search
    letI := v.equality
    let z := y.sample r.hit
    (w.letters v a hd ((by decide : 7 ≤ 9).trans z.size.1) z.recognize,
      Work.units (Work.base J.degree) d r.listed)

def recover : Action w a × ℕ := w.identify w.context.seed hd bound

theorem search_bound {M : ℕ} (hM : 16 ≤ M) (hb : J.degree + 1 ≤ M)
    (hD : d + 2 ≤ M) (hL : listingBound d J.degree ≤ M) :
    (w.recover hd bound).2 ≤ M^44 := by
  unfold recover identify
  split
  · exact Nat.zero_le _
  · exact Work.units_bound hM (max_le hM hb) hD
      ((w.presentation _ hd bound _).search.bound.trans hL)

end GI.Faithful.Layer.PerfectStep
