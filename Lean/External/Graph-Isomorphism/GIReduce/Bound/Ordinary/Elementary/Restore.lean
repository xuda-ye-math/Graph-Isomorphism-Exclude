module

public import GIReduce.Bound.Ordinary.Elementary.Entry

@[expose] public section

/-!
# Shifting an untrusted affine answer back to the pair group

The operation affects only the representative and the embedding of
the generators. Every output is short. Exactness follows when the
affine fiber is complete.
-/

namespace GI.Faithful.Ordinary.Elementary.Entry

open GI.Faithful.Layer GI.Position.Equalizer GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} (e : Entry B U) [v : B.VectorLayer U]

def restore (r : e.frame.Clipped) : (j.single hd).Pairs :=
  ⟨Dispatch.Result.shift (listGroup e.pair.generators).subtype e.pair.rep r.data,1⟩

theorem restore_short (r : e.frame.Clipped) : (j.single hd).ShortList (e.restore r) := by
  let t := j.single hd
  intro a ha
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp ha
  have hl := r.short z hz
  rw [Nat.card_eq_fintype_card,pair_card,← two_mul,← sq] at hl
  rw [List.length_map]
  exact hl.trans ((Nat.pow_le_pow_left (show 2*t.points ≤ 4*t.points by omega) _).trans t.step_cap)

theorem restore_exact (r : e.frame.Clipped) (hr : e.job.Exact r)
    (y : (j.single hd).Source × (j.single hd).Source) :
    y ∈ answers (e.restore r).answer ↔ y ∈ e.pair.solutions ∧
      (j.single hd).quotient B y.1 = (j.single hd).quotient B y.2 := by
  let _ := ChiefStep.section_normal (B := B.group) (U := U.group)
  let u : e.job.Reply := ⟨r.data,hr,r.short⟩
  have he : answers (e.restore r).answer = constrained ((j.single hd).quotient B)
      {position j hd} e.pair :=
    Site.shift_exact (j.single hd).pairDomain e.site (B.factor U) e.bounded
      (B.kernel U v.strict.le) (B.chart U) u
  rw [he,singleton]
  exact and_congr_right' (full_iff _ y)

variable (hb : j.cover.denominator ≤ B.group) (z : (j.single hd).Pairs)
    (a : GeneratorCoset ((j.single hd).Source × (j.single hd).Source))
    (ha : (j.single hd).agrees U a)

theorem restore_valid (hz : (j.single hd).Valid U z) (he : z.answer = some a)
    (r : (make hb a ha).frame.Clipped) (hr : (make hb a ha).job.Exact r) :
    (j.single hd).Valid B ((make hb a ha).restore r) := by
  intro y
  rw [restore_exact _ r hr]
  have hp := hz y
  rw [he] at hp
  have hh : (make hb a ha).pair.solutions = a.solutions :=
    compact_exact _ (j.single hd).pairDomain.member_iff a
  rw [hh]
  refine ⟨fun ⟨hy,hm⟩ => ⟨(hp.mp hy).1,(hp.mp hy).2.1,hm⟩,?_⟩
  rintro ⟨hl,hr,hq⟩
  exact ⟨hp.mpr ⟨hl,hr,congrArg (Wreath.map _ (B.passage U v.strict.le)) hq⟩,hq⟩

end GI.Faithful.Ordinary.Elementary.Entry
