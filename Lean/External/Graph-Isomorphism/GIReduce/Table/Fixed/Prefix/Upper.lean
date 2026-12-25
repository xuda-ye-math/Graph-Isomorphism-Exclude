module

public import GIReduce.Table.Fixed.Prefix.Scale

@[expose] public section

/-!
# A table on an arbitrary action trivial on the lifted radical

For each orbit, descend its action, compute a restricted marking, and
pull the marking back to the original group. All coset operations still
use the original numbering. The charge includes the computation of the
lifted action and the marks for the current row.
-/

namespace GI.Tables.Fixed.Prefix

open GI.Faithful GI.Tables.Fixed.Cost GI.Tables.Fixed.Radical

variable {G H : Type} [Group G] [Group H] {d s k a : ℕ}
    {x : ImageTask d k} {R : Numbered d s G}
    (D : Projection d s x.b H x.P) (S : Scope R H) (r : Rates) (t : Tables.Input G)
    (hd : 5 ≤ d) (aut : Simple.ExceptionalAut d a) (z : Done x a)

def orbit : OrbitSolver R (rates r a) t (z.base.group.comap D.project) :=
  fun τ hb i c =>
    let τ' := D.descendRows τ hb
    let hb' := D.descend_ker τ hb
    let marks := z.restriction hd τ' hb' i (LocalCap.narrow_bound aut)
    let w := D.pullRestriction τ hb marks
    .charge (t.measure R ^ (18 + r.operation) + z.price hd τ' hb' i r (t.measure R))
      (w.solve S r t (by omega) c)

def upper : At D R (rates r a) t z.base :=
  OrbitSolver.all S t (by omega) (orbit D S r t hd aut z)

variable (f : Replies R (rates r a) t)

theorem upper_sound : Sound t f (upper D S r t hd aut z) := by
  apply OrbitSolver.sound
  intro n τ hb i c ht hc hv
  let τ' := D.descendRows τ hb
  let hb' := D.descend_ker τ hb
  let marks := z.restriction hd τ' hb' i (LocalCap.narrow_bound aut)
  let w := D.pullRestriction τ hb marks
  dsimp only [orbit,Valid,Query.requests] at hv
  dsimp only [orbit,Query.run]
  exact w.solve_exact S r t (by omega) c f ht hc hv

theorem upper_compact : Compressed t f (upper D S r t hd aut z) :=
  OrbitSolver.compressed _ _ _ _ _

variable (F : First x) (hf : IsMulCommutative F.U) (hN : x.N ≤ t.measure R)
    (hg : S.gens.length ≤ t.measure R ^ 3)

include hf hN hg in
theorem orbit_priced : OrbitSolver.Priced t (orbit D S r t hd aut z) f := by
  intro n τ hb i c hn hc
  let τ' := D.descendRows τ hb
  let hb' := D.descend_ker τ hb
  let marks := z.restriction hd τ' hb' i (LocalCap.narrow_bound aut)
  let w := D.pullRestriction τ hb marks
  have ⟨hs,hp,ha,hm⟩ := bounds R t r a
  have ho := orbit_bound t r a S hn hg ((z.points_le hd τ' hb' i F hf hN).trans hp)
  have hw := Size.mul ho (Size.one ((z.area_le hd τ' hb' i F hf hN hn).trans ha))
  have he := w.solve_within S r t (show 1 ≤ d by omega) c f hw hc
  have h₂ := (PrimitiveCost.two R t r 0).trans hs
  have hz := Size.plus h₂ ((PrimitiveCost.bound R t r 0 18).trans (Nat.pow_le_pow_left hs _))
    (Size.one ((z.price_le hd τ' hb' i F hf r hN hn).trans hm))
  have hres := reserve R t r a
  rw [← pow_mul,← pow_mul,← pow_mul] at he
  have h20 := Nat.pow_le_pow_left hres 20
  have h13 := Nat.pow_le_pow_left hres 13
  rw [← pow_mul] at h20 h13
  apply Charges.raise (Charges.charge _ he)
  · exact (Size.up h₂ (Size.plus h₂ hz le_rfl) (by decide)).trans h20
  · exact (Size.up h₂ le_rfl (by decide)).trans h20
  exact (Size.up h₂ le_rfl (by decide)).trans h13

include hf hN hg in
theorem upper_metered : Metered t f 0 1 (upper D S r t hd aut z) := by
  refine OrbitSolver.metered S t (by omega) (orbit D S r t hd aut z) f ?_ (orbit_priced D S r t hd aut z f F hf hN hg)
  intro m τ hb i c
  dsimp only [orbit,Query.run]
  exact Label.Restriction.solve_compact S r t _ _ c f

end GI.Tables.Fixed.Prefix
