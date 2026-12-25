module

public import GIReduce.Bound.Ordinary.Nonprincipal.Table
public import GIReduce.Bound.Ordinary.Elementary.Allowance

@[expose] public section

/-!
# The packet and request limits of the projected orbit table

The degree is the original top degree and the generator list is
the image of the affine cover list. The order bound uses the actual
image of the top. No larger symmetric group enters the estimate.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)

open GI.Bound GI.Tables

variable (he : F.Exact) (u : q.OrbitGrid F w) (h : q.orbitValid F w he u = true)
    {c : Rules} {r : Rates}

private theorem packet_compact {G : Type} [Group G] {s n : ℕ}
    (R : Numbered d s G) (a : Tables.Input G) (hl : 16 ≤ n) (hs : s+1 ≤ n)
    (ht : a.rows+1 ≤ n) (hg : R.gens.length ≤ n) (hc : ∀ i j, Compact s (a.cell i j)) :
    a.measure R ≤ n^14 := by
  apply Size.packet _ hl hs ht
  · simpa only [Tables.Input.packet,List.length_map] using hg
  intro i j z hz
  change (a.cell i j).map (GeneratorCoset.project R.action) = some z at hz
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
  change (y.generators.map R.action).length ≤ _
  rw [List.length_map]
  exact ((hc i j y hy).trans (Nat.pow_le_pow_left (le_of_lt hs) _)).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

include hn

theorem orbit_packet :
    (q.orbitChecked F w he u h).measure (q.orbitNumbered F he) ≤
      ((j.single hd).measure^12)^14 := by
  let n := (j.single hd).measure
  have hl : 16 ≤ n := q.leaf.size.large
  have h₂ := (by decide : 2 ≤ 16).trans hl
  have ht : F.degree + 1 ≤ n := by
    have ht := (j.single hd).degree_le
    change j.degree + 1 + 2 ≤ n at ht
    have := F.degree_le
    omega
  have hext : n ≤ n^12 := Nat.le_self_pow (by decide) _
  have hi : (w.orbitLayer (q.gamma F)).count + 1 ≤ n^12 := by
    have hn' := (w.orbit_count (q.gamma F) q.leaf.simple hn).trans q.leaf.size.dimension
    exact Size.up h₂ (Size.add h₂ hn' (Nat.one_le_pow _ _ (by omega))) (by decide)
  refine packet_compact (q.orbitNumbered F he) (q.orbitChecked F w he u h)
    (hl.trans hext) (ht.trans hext) hi ?_ (q.orbitProjectCell_short F w he u)
  exact (List.length_map _).le.trans q.leaf.size.gens

theorem orbit_measure :
    (q.orbitChecked F w he u h).measure (q.orbitNumbered F he) ≤
      (Matching.packet Available.extent).eval (Scales.mk d).P j.measure := by
  rw [Matching.packet_eval,Available.extent,Monomial.eval,pow_zero,one_mul,pow_mul]
  exact (q.orbit_packet F w hn he u h).trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (j.single_size hd) _) _)

theorem orbit_limits (H : Matching.Support c r Available.extent j) :
    Ordinary.Table.Limits F c r (q.orbitNumbered F he) (q.orbitChecked F w he u h) := by
  have hm := q.orbit_measure F w hn he u h
  have ht := q.top_size F he
  refine ⟨?_,?_,?_,fun h₀ => (ht.trans h₀.le).trans (Nat.zero_le _)⟩
  · apply le_trans _ H.bits
    rw [Matching.bits,Matching.packet_eval,Monomial.substitute_eval]
    exact Nat.pow_le_pow_left (Monomial.mono_size _ _ hm) _
  · have hs : F.topLog ≤ F.scale := by unfold Ordinary.Frame.scale; omega
    exact (ht.trans hs).trans (Nat.le_mul_of_pos_right _
      (c.ambient.pos (Scales.mk d).P_pos (Nat.succ_pos _)))
  · apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos F.maxLog))
    apply le_trans _ H.degree
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (Ordinary.Frame.log_pos j))
    rw [Monomial.substitute_eval]
    refine Nat.add_le_add (Monomial.mono_size _ _ ?_) (by simp [Monomial.eval])
    rw [Matching.logs,Monomial.eval,pow_one]
    exact (Matching.packet Available.extent).log_substitute _ hm

end GI.Faithful.Ordinary.Elementary.Task
