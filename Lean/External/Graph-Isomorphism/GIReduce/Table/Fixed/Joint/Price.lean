module

public import GIReduce.Table.Fixed.Joint.Run

@[expose] public section

/-!
# Cost of the joint-image algorithm

The bound includes preparing all lifted cells, the first projection
of the final answer, and a conversion fee for every forwarded request.
The ambient group still occurs only once in each question.
-/

namespace GI.Tables.Fixed.Joint.Labelling

open GI.Faithful GI.Tables.Label

variable {G H P : Type} [Group G] [Group H] [Group P] {d s k W : ℕ}
    {R : Numbered d s G} {E : Extension d H P} {τ : RightAction H (Fin k)} {i : Fin k}
    (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (z : Labelling E τ i) (h : Fits R z.extra r t) (a : Cells H k)
    (f : Replies R r t) (hw : z.basis S r ≤ W) (ho : t.measure R ^ r.operation ≤ W)

include hw in
theorem basis_scale : Scale (addAuxiliary R z.extra) (internal r) z.localInput W :=
  Label.Orbit.valid_scale _ _ _ hw

include hw in
theorem setup (ho : t.measure R ^ r.operation ≤ W) :
    units s k z.n * t.measure R ^ r.operation ≤ W ^ 26 := by
  have hh := z.basis_scale S r hw
  have hk := Label.Orbit.count (z.scope S) (internal r) z.localInput hw
  have he := Nat.pow_le_pow_left (Size.add hh.two (Size.one hk) (Size.one hh.one)) 2
  rw [← Nat.pow_mul] at he
  have hf : s + z.n + 1 ≤ W := hh.degree
  exact Size.up hh.two (Size.mul (Size.mul he (Nat.pow_le_pow_left hf 4)) (Size.one ho)) (by decide)

theorem square (h₂ : 2 ≤ W) {a : ℕ} (ha : a ≤ 52) : W ^ a ≤ (W ^ 26) ^ 2 := by
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by omega) ha

include hw ho in
theorem solve_within :
    Query.Within (fun q => q.val.measure R) f (z.solve S r t hd h a)
      ⟨(W ^ 26) ^ 19,(W ^ 26) ^ 2,(W ^ 26) ^ 13⟩ := by
  let service := induced R z.extra r t z.localInput h f
  have he := (E.restriction z.labels).solve_within (z.scope S) (internal r)
    z.localInput hd _ service hw ((z.projection S).compact a)
  have hi := relay_within R z.extra r t z.localInput h (z.inner S r hd a) f he
  have h₂ := (z.basis_scale S r hw).two
  have hu : W ≤ W ^ 26 := Nat.le_self_pow (by decide) _
  have hl := h₂.trans hu
  have hf : fee R r t (W ^ 26) ≤ (W ^ 26) ^ 15 :=
    Size.mul le_rfl (Size.one (ho.trans hu))
  have hq := square h₂ (by decide : 41 ≤ 52)
  have hr := Size.plus hl (square h₂ (by decide : 43 ≤ 52)) (Size.mul hq hf)
  have ht := Size.plus hl (Size.one (z.setup S r t hw ho)) hr
  rw [solve,Query.Within,Query.localCost,Query.localCost_bind,Query.localCost,Nat.add_zero,
    Query.requests,Query.requests_bind,Query.requests,List.append_nil]
  exact ⟨(Nat.add_le_add_left hi.1 _).trans ht,hi.2.1.trans hq,hi.2.2⟩

end GI.Tables.Fixed.Joint.Labelling
