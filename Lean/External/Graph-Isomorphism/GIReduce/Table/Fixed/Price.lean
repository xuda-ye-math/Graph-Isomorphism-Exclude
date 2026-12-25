module

public import GIReduce.Table.Fixed.VisitPrice

@[expose] public section

/-!
# Uniform bound on the actual fixed-series dialogue

The induction uses the computed number of rows at each level, including
the full section at an abelian step. The work and number of requests
are bounded by L^61 and the size of each request by L^13. The two group
estimates concern abelian mass and nonabelian multiplicity separately.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.ChiefStep GI.Tables.Fixed.Cost GI.Tables.PrimitiveCost

variable {G H : Type} [Group G] [Group H] {s d n i c : ℕ}
    {R : Numbered d s G} (S : Scope R H) {r : Rates} (t : Tables.Input G) (hd : 1 ≤ d)
    (M : Merge r d) {K U : Subgroup H} (f : Replies R r t)

namespace Factor

variable [K.Normal] [U.Normal] (A : Factor s K U) (next : Solver R r t U)

theorem stage_price (hm : M.Priced) (ih : Metered t f i c next) (hc : 1 ≤ c)
    (hnarrow : ¬ IsMulCommutative (sectionGroup K U) → ShortPower K U (t.measure R))
    (hr : radix K U ≤ t.measure R ^ 4) :
    Metered t f (i + 1) (c + radix K U ^ 3 * c)
      (fun ρ hb z => A.stage S t hd M next ρ hb z) := by
  intro n ρ hb z hpos hn hz
  let p := A.orbits ρ
  let visit := A.visit S t hd M next ρ hb z
  have ha := A.advance_price S t hd M f next hm ih hnarrow hr ρ hb z hn hz
  have hsmall := p.advance_compact S visit f (A.visit_compact S t hd M f next ρ hb z)
  have he := ih p.action p.kernel _ (p.count_pos hpos) (p.count_le.trans hn) hsmall
  have hstep := Charges.bind (k := next p.action p.kernel) ha he
  have hu := charge_stage (radix K U) i (two R t r 0) hpos p.count_le hc
  have hfee : setup (t.measure R) * t.measure R ^ r.operation ≤ L R r t ^ 33 :=
    Size.mul (Nat.pow_le_pow_left (packet R t r 0) 32) (Size.one (op R t r 0))
  exact Charges.raise (Charges.charge _ hstep)
    ((Nat.add_le_add_right hfee _).trans hu) ((Nat.le_add_left _ _).trans hu) le_rfl

end Factor

namespace Chain

theorem step_coefficient [K.Normal] [U.Normal] (A : Factor s K U) (D : Chain H s U) :
    coefficient (step A D).sizes =
      coefficient D.sizes + Factor.radix K U ^ 3 * coefficient D.sizes := by
  rw [sizes, Factor.radix]
  split
  · rw [coefficient]
  · simp

theorem step_mass [Finite H] [K.Normal] [U.Normal] (A : Factor s K U) (D : Chain H s U) :
    max (Factor.radix K U) D.sizes.prod ≤ (step A D).sizes.prod := by
  rw [sizes, Factor.radix]
  split
  · rw [List.prod_cons]
    exact max_le (Nat.le_mul_of_pos_right _ D.sizes_pos) (Nat.le_mul_of_pos_left _ Nat.card_pos)
  · exact max_le (Nat.zero_le _) le_rfl

variable (D : Chain H s K)

theorem metered (hm : M.Priced) (hnarrow : D.narrow (t.measure R))
    (hcost : D.sizes.prod ≤ t.measure R ^ 4) :
    Metered t f D.depth (coefficient D.sizes) (D.run S t hd M) := by
  have := S.finite
  induction D with
  | top =>
    intro n ρ hb z
    exact terminal_metered S t hd f ρ hb z
  | step A tail ih =>
    rw [narrow] at hnarrow
    obtain ⟨hr, ht⟩ := max_le_iff.mp ((step_mass A tail).trans hcost)
    rw [step_coefficient]
    intro n ρ hb z
    exact A.stage_price S t hd M f _ hm (ih hnarrow.2 ht)
      (coefficient_positive _) hnarrow.1 hr ρ hb z

theorem within (hm : M.Priced) (hnarrow : D.narrow (t.measure R))
    (hcost : D.sizes.prod ≤ t.measure R ^ 4)
    (ρ : RightAction H (Fin n)) (hb : K ≤ ρ.toPerm.ker) (z : Cells H n)
    (hpos : 1 ≤ n) (hn : n ≤ t.measure R ^ 4) (hz : SmallCells s z) :
    Query.Within (fun q => q.val.measure R) f (D.run S t hd M ρ hb z)
      (bill R r t (L R r t ^ 61)) := by
  have := S.finite
  have h := D.metered S t hd M f hm hnarrow hcost ρ hb z hpos hn hz
  have h₂ : 2 ≤ L R r t := two R t r 0
  have hdepth : D.depth + 1 ≤ L R r t ^ 3 :=
    Size.add h₂ ((D.depth_le S).trans (Nat.pow_le_pow_left (degree R r t) 2))
      (Nat.one_le_pow _ _ (by omega))
  have hsq : n ^ 2 ≤ L R r t ^ 8 := by
    rw [show 8 = 4 * 2 from rfl, Nat.pow_mul]
    exact Nat.pow_le_pow_left (rows R r t hn) _
  have hc := (D.price hcost).trans (Nat.pow_le_pow_left (packet R t r 0) 16)
  have hu : charge (L R r t) n D.depth (coefficient D.sizes) ≤ L R r t ^ 61 :=
    Size.mul hsq (Size.mul (Size.mul hdepth hc) (le_refl ((L R r t) ^ 34)))
  exact Charges.raise h hu hu le_rfl

end Chain

end GI.Tables.Fixed
