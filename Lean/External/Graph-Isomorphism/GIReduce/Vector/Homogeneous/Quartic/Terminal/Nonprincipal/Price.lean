module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Nonprincipal.Visible
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Relative
public import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Scale
public import GIReduce.Bound.Ordinary.Elementary.CellLedger

@[expose] public section

/-!
# Nonprincipal table size and local work

The input is measured in the original permutation presentation. The
parameter label on that presentation is irrelevant to the packet size.
Only local cell work is transferred to the quartic scale.
-/

namespace GI.Vector.Affine

open GI.Faithful GI.Tables GI.Vector.Homogeneous GI.Bound

variable {p d n a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}

theorem Frame.SmallTable.presentation_measure {t : Tables.Input N.G}
    (h : N.SmallTable n t) (hz : N.Bounds n) :
    t.measure (Relative.presentation N) ≤ (n^12)^14 := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have h₁ := (by decide : 1 ≤ 16).trans hz.large
  have hl := hz.large.trans (Nat.le_self_pow (by decide : 12 ≠ 0) _)
  have next {u : ℕ} (hu : u ≤ n^6) : u+1 ≤ n^12 :=
    Size.up h₂ (Size.add h₂ hu (Nat.one_le_pow _ _ h₁)) (by decide)
  apply Size.packet _ hl (next hz.degree) (next h.rows)
  · simp only [Input.packet,List.length_map]
    exact hz.gens
  intro i j c hc
  let R := Relative.presentation N
  change (t.cell i j).map (GeneratorCoset.project R.action) = some c at hc
  obtain ⟨z,he,rfl⟩ := Option.map_eq_some_iff.mp hc
  change (z.generators.map R.action).length ≤ _
  rw [List.length_map]
  apply (h.short i j z he).trans
  rw [Nat.card_eq_fintype_card]
  exact (Size.mul hz.degree hz.degree).trans (Nat.le_self_pow (by decide) _)

namespace Job.Seed

def fullTableSize : Monomial := ⟨0,12*14⟩

def fullTablePrice (a : ℕ) : Monomial := ⟨12 + pairPower a,12 + pairPower a⟩

variable {x : Job N} (w : x.Seed) (h : Simple.ExceptionalAut.{0} d a)
    (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

theorem full_measure (hz : N.Bounds n) :
    (w.fullTable h hs hn).measure (Relative.presentation N) ≤
      fullTableSize.eval (Scales.mk d).P n := by
  change _ ≤ (Scales.mk d).P ^ 0 * n ^ (12*14)
  rw [pow_zero,one_mul,Nat.pow_mul]
  exact (w.full_size h hs hn hz).presentation_measure hz

theorem full_priced (hd : 5 ≤ d) (hz : N.Bounds n) :
    w.fullFee h hs hn ≤ (fullTablePrice a).eval (GI.Quartic.workScale d) n := by
  apply le_trans _ (GI.Quartic.old_eval_le hd (fullTablePrice a) n)
  change _ ≤ (Scales.mk d).F ^ (12 + pairPower a) * n ^ (12 + pairPower a)
  rw [← Nat.mul_pow]
  exact w.full_price h hs hn hd hz

end Job.Seed

end GI.Vector.Affine
