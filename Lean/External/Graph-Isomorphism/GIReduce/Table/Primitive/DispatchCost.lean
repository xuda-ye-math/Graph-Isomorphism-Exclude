module

public import GIReduce.Table.Primitive.Scale

@[expose] public section

/-!
# A uniform price for one primitive pair

Charge the image search even if it exceeds its cap or if a transporter
cannot be found. A successful enumeration pays the listed conjunction
price. On overflow the caller adds only the residual service charge.
-/

namespace GI.Tables.Layer

open GI.Faithful GI.Tables.PrimitiveCost

variable {G : Type} [Group G] {n m d s k : ℕ} {r : Rates}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (a b : Fin m)
    (c : Cells G n) (u : G) (t : Tables.Input G)
    (hd : 1 ≤ d) (hn : n ≤ t.rows)
    (hp : (p.children a).action.Primitive)
    (hl : ¬ (p.children a).points.length ≤ d)
    (M : PrimitiveService r d k) (f : ∀ q : r.Request R t, q.val.Reply)

include hn in
theorem search_bound (r : Rates) (k : ℕ) :
    p.units R a t k * t.measure R ^ r.operation ≤ B R t r k ^ 19 := by
  let L := B R t r k
  have h₂ : 2 ≤ L := two R t r k
  have ht := t.header R
  have hN : t.measure R ≤ L := packet R t r k
  have hm := p.parent_count
  have hg := t.gens_le R
  have hz : (stabilizerList R σ a).length ≤ L ^ 3 :=
    le_trans (stabilizerList_length R a)
      (Size.mul (Size.one (by omega : m ≤ L))
        (Size.mul (Size.one h₂) (Size.one (by omega : R.gens.length ≤ L))))
  have h₁ := le_trans (p.prepare_bound R a t hn) (Nat.pow_le_pow_left hN _)
  have hr := PrimitiveCost.reserve h₂ (cap R t r k) hz
  have hs := Size.add h₂ (Nat.pow_le_pow_left (show s ≤ L by omega) 2)
    (Nat.one_le_pow _ _ (by omega))
  exact Size.mul (Size.plus h₂ (Size.plus h₂ h₁ hr) hs) (Size.one (op R t r k))

include hn in
theorem listed_bound (k : ℕ) {l : List (σ.stabilizer a)}
    (hl : l.length ≤ limit R t k) (hc : SmallCells s c) :
    let L := B R t r k
    Query.Within (fun q => q.val.measure R) f (p.listed R a c u r t hd l)
      ⟨L ^ 19, L ^ 2, L ^ 13⟩ := by
  let L := B R t r k
  have h₂ : 2 ≤ L := two R t r k
  have ht := t.header R
  have hN : t.measure R ≤ L := packet R t r k
  have h₁ := Size.one (le_trans hl (cap R t r k))
  have hs := Size.add h₂ (Nat.pow_le_pow_left (show s ≤ L by omega) 2)
    (Nat.one_le_pow _ _ (by omega))
  have hcost := Size.plus h₂ (Size.mul (Size.mul h₁ hs) (Size.one (op R t r k)))
    (Size.mul h₁ (Size.mul (Size.one (show n + 1 ≤ L by omega)) (bound R t r k 15)))
  exact Charges.raise (p.listed_within R a c u r t hd f l hc) hcost
    (Size.mul h₁ (Size.one (show n ≤ L by omega))) (Nat.pow_le_pow_left hN _)

theorem dispatch_bound (hm : M.Priced) (hc : SmallCells s c) :
    let L := B R t r k
    Query.Within (fun q => q.val.measure R) f (p.dispatch R a c u t hd hn hp hl M)
      ⟨L ^ 19, L ^ 2, L ^ 13⟩ := by
  unfold dispatch
  split
  · rename_i l he
    exact p.listed_bound R a c u t hd hn f k (Bounded.representatives_valid he).1 hc
  · rename_i he
    have hx := hm R t (p.residual R a c u t hn hp hl he) f hc
    have h₂ := two R t r k
    dsimp only
    rw [Query.Within, Query.localCost_bind, Query.requests_bind, Query.localCost, Query.requests,
      List.append_nil, Nat.add_zero]
    exact Charges.raise hx (Size.up h₂ (Size.one (work R t r k)) (by decide))
      (Size.up h₂ (Size.one (calls R t r k)) (by decide))
      (Size.up h₂ (Size.one (bits R t r k)) (by decide))

theorem resolve_bound (hm : M.Priced) (hc : SmallCells s c) :
    let L := B R t r k
    Query.Within (fun q => q.val.measure R) f (p.resolve R a b c t hd hn hp M)
      ⟨L ^ 20, L ^ 2, L ^ 13⟩ := by
  have h₂ := two R t r k
  unfold resolve
  split
  · exact Charges.raise (p.within R a b c r t _ hn f hc)
      (Size.up h₂ (bound R t r k 15) (by decide)) (Nat.one_le_pow _ _ (by omega))
      (Nat.pow_le_pow_left (packet R t r k) _)
  have hu := Size.add h₂ (p.search_bound R a t hn r k)
    (show B R t r k ^ 19 ≤ _ from le_rfl)
  apply Charges.raise _ hu le_rfl le_rfl
  apply Charges.charge
  split
  · exact Charges.done _
  · exact p.dispatch_bound R a c _ t hd hn hp _ M f hm hc

end GI.Tables.Layer
