module

public import GIReduce.Bound.Ordinary.Elementary.Bounds
public import GIReduce.Vector.Affine.Entries.Number
public import GIReduce.Bound.Ordinary.Matching.Limits

@[expose] public section

/-!
# A common bound for tables on affine covers

A composition bound on the entire permutation group allows the
table procedure to work in this group directly. The cover degree,
number of entries and all generator lengths are included in the
bound on the packet. No order bound on the vector space is needed.
-/

namespace GI.Vector.Affine.Frame

open GI.Faithful GI.Tables

variable {d p s : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d)

def available [DecidableEq P] (hg : GammaHat d N.G) : Numbered d (Fintype.card P) N.G where
  action := N.numbered.toPerm
  injective := N.numberedDomain.faithful
  gens := N.gens
  generated := N.generated
  classBound := hg

structure SmallTable (s : ℕ) (t : Tables.Input N.G) : Prop where
  rows : t.rows ≤ s^6
  short : ∀ i j z, t.cell i j = some z → z.generators.length ≤ Nat.card P * Nat.card P

variable {N} {t : Tables.Input N.G} (h : N.SmallTable s t) (hz : N.Bounds s)
    [DecidableEq P] (hg : GammaHat d N.G)

include h hz in
theorem SmallTable.measure :
    t.measure (N.available hg) ≤ (s^12)^14 := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have h₁ := (by decide : 1 ≤ 16).trans hz.large
  have hl := hz.large.trans (Nat.le_self_pow (by decide : 12 ≠ 0) _)
  have next {u : ℕ} (hu : u ≤ s^6) : u+1 ≤ s^12 :=
    Size.up h₂ (Size.add h₂ hu (Nat.one_le_pow _ _ h₁)) (by decide)
  apply Size.packet _ hl (next hz.degree) (next h.rows)
  · simp only [Input.packet,List.length_map]
    exact hz.gens
  intro i j c hc
  let R := N.available hg
  change (t.cell i j).map (GeneratorCoset.project R.action) = some c at hc
  obtain ⟨z,he,rfl⟩ := Option.map_eq_some_iff.mp hc
  change (z.generators.map R.action).length ≤ _
  rw [List.length_map]
  apply (h.short i j z he).trans
  rw [Nat.card_eq_fintype_card]
  exact (Size.mul hz.degree hz.degree).trans (Nat.le_self_pow (by decide) _)

end GI.Vector.Affine.Frame
