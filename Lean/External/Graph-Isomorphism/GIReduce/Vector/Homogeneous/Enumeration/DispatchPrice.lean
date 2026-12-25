module

public import GIReduce.Vector.Homogeneous.Enumeration.Dispatch

@[expose] public section

/-!
# Uniform price of the row dispatch

On short blocks one request suffices. On long blocks every listed
permutation is paid for by the primitive image threshold. This gives
the same logarithmic parameter scale for work, calls and bits.
-/

namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G L : Type} [Group G] [Group L] {d k s m n e b : ℕ}
    {μ : G →* L} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    {r : Rates} (M : Service d r e b) (R : Numbered k s G) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (hg : GammaHat d L)
    (p : Layer ρ σ) (hn : n ≤ t.rows) (hf : μ.ker ≤ ρ.toPerm.ker) (c : Cells G n)
    (a : Fin m) (hp : (p.children a).action.Primitive) (u : G)

def exponent (r : Rates) (e b : ℕ) := 12 + r.operation + e + b

abbrev W (r : Rates) (d e b N : ℕ) := amount d (exponent r e b) N

theorem size_le (d : ℕ) {i N : ℕ} (hN : 1 ≤ N) (hi : i ≤ exponent r e b) :
    N ^ i ≤ W r d e b N :=
  (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ ((Scales.mk d).P_pos)) _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos ((Scales.mk d).P_pos) hN) hi)

theorem scale (r : Rates) (d e b : ℕ) :
    Label.Scale R r t (W r d e b (t.measure R)) := by
  have hN : 1 ≤ t.measure R := le_trans (by decide) (t.min_measure R)
  exact ⟨(Nat.le_self_pow (by decide : 1 ≠ 0) _).trans
    (size_le _ hN (by unfold exponent; omega)),size_le _ hN (by unfold exponent; omega)⟩

theorem cap_le (r : Rates) (d e b : ℕ) :
    cap d (t.measure R) ≤ W r d e b (t.measure R) := by
  have hN : 1 ≤ t.measure R := le_trans (by decide) (t.min_measure R)
  have h := Nat.mul_pos ((Scales.mk d).P_pos) hN
  rw [cap,imageCap,GI.Bound.Monomial.eval,← Nat.mul_pow]
  exact Nat.pow_le_pow_right h (show 10 + 1 ≤ exponent r e b by unfold exponent; omega)

include hn in
theorem search_bound (r : Rates) (d e b : ℕ) :
    units R t p a d * t.measure R ^ r.operation ≤ W r d e b (t.measure R) ^ 19 := by
  let w := W r d e b (t.measure R)
  have h := scale R t r d e b
  have ht := t.header R
  have hm := p.parent_count
  have hz : (Layer.stabilizerList R σ a).length ≤ w ^ 3 :=
    (Layer.stabilizerList_length R a).trans
      (Size.mul (Size.one ((show m ≤ t.measure R by omega).trans h.packet))
        (Size.mul (Size.one h.two) (Size.one ((t.gens_le R).trans h.packet))))
  have h₁ := (p.prepare_bound R a t hn).trans (Nat.pow_le_pow_left h.packet _)
  have hr := PrimitiveCost.reserve h.two (cap_le R t r d e b) hz
  exact Size.mul (Size.plus h.two (Size.plus h.two h₁ hr) h.gens) (Size.one h.operation)

variable (f : Replies R r t) (hsmall : k ≤ d + s) (hs : SmallCells s c)

include hsmall hs in
theorem dispatch_cost :
    let w := W r d e b (t.measure R)
    Query.Within (fun q => q.val.measure R) f (dispatch M R t hd hk hg p hn hf c a hp u)
      ⟨w ^ 19,w ^ 2,w ^ 13⟩ := by
  let w := W r d e b (t.measure R)
  have h := scale R t r d e b
  have ht := t.header R
  unfold dispatch
  split
  · rename_i hb
    unfold Layer.align
    split
    · exact Charges.done _
    apply Charges.raise (p.send_within R a c u r t (hb.trans hk) hn f _ hs)
    · exact Size.up h.two (h.fee 14) (by decide)
    · exact Nat.one_le_pow _ _ h.one
    exact Nat.pow_le_pow_left h.packet _
  rename_i hb
  split
  · rename_i l he
    have h₁ := Size.one (((Image.covers _ _ (Layer.stabilizerList_exact R a) he).1).trans
      (cap_le R t r d e b))
    have hc := Size.plus h.two (Size.mul (Size.mul h₁ h.gens) (Size.one h.operation))
      (Size.mul h₁ (Size.mul (Size.one ((show n + 1 ≤ t.measure R by omega).trans h.packet))
        (h.fee 15)))
    exact Charges.raise (p.listed_within R a c u r t _ f l hs) hc
      (Size.mul h₁ (Size.one ((show n ≤ t.measure R by omega).trans h.packet)))
      (Nat.pow_le_pow_left h.packet _)
  · rename_i he
    let y := aligned p a c u
    have hc := M.cost (y.nested (root R)) t hk (block R t p a hn hp hg hf (lt_of_not_ge hb) he)
      (y.restricted (root R)) f hsmall ((y.scope (root R)).length) (y.restricted_small (root R) hs)
    have hpos := Nat.mul_pos ((Scales.mk d).P_pos) (show 0 < t.measure R by omega)
    have he' : amount d e (t.measure R) ≤ w :=
      Nat.pow_le_pow_right hpos (by unfold exponent; omega)
    have hb : amount d b (t.measure R) ≤ w :=
      Nat.pow_le_pow_right hpos (by unfold exponent; omega)
    rw [Query.Within,Query.localCost_bind,Query.requests_bind,Query.localCost,Query.requests,
      List.append_nil,Nat.add_zero]
    exact Charges.raise hc (Size.up h.two (Size.one he') (by decide))
      (Size.up h.two (Size.one he') (by decide)) (Size.up h.two (Size.one hb) (by decide))

include hsmall hs in
theorem pair_cost (j : Fin m) :
    let w := W r d e b (t.measure R)
    Query.Within (fun q => q.val.measure R) f (pair M R t hd hk hg p hn hf c a hp j)
      ⟨w ^ 20,w ^ 2,w ^ 13⟩ := by
  let w := W r d e b (t.measure R)
  have h := scale R t r d e b
  have hw := Size.add h.two (search_bound R t p hn a r d e b) (le_refl (w ^ 19))
  apply Charges.raise _ hw le_rfl le_rfl
  apply Charges.charge
  split
  · exact Charges.done _
  exact dispatch_cost _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsmall hs

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
