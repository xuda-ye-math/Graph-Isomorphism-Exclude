module

public import GIReduce.Table.Label.Active

@[expose] public section

/-!
# A transitive table determined by restricted labels

The row stabilizer preserves the active set and contains its pointwise
stabilizer. These conditions allow the original distinct row labels to
be used throughout the recursion without restoring any omitted points.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d n m u k W : ℕ}
    {R : Numbered d s G} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {p : Layer ρ σ} {A : Finset (Fin n)} {τ : RightAction H (Fin k)} {i : Fin k}

structure Restriction (τ : RightAction H (Fin k)) (i : Fin k) (p : Layer ρ σ)
    (A : Finset (Fin n)) (d u : ℕ) where
  mode : Active p A d u
  positive : 1 ≤ A.card
  stable : Preserves ρ (τ.stabilizer i) A
  detect : ρ.atPoints A ≤ τ.stabilizer i

namespace Restriction

open GI.Tables.Label.Orbit

variable (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (z : Restriction τ i p A d u)

def problem : Input ρ A (τ.stabilizer i) ⊤ ⊤ :=
  ⟨⟨z.stable,Subgroup.le_normalizer_of_normal, (top_sup_eq _).symm,inf_le_right.trans z.detect⟩,
   Orbit.stabilizer S τ i,⟨S.base.gens,S.base.generated⟩⟩

def scale := (z.problem S).scale S r t (rows S τ i) (rows S τ i) m u

def build : Built (τ.stabilizer i) ⊤ d (z.scale S r t) A.card (allowance m u) :=
  z.mode.build S ((z.problem S).degree S r t _ _ m u)
    ((z.problem S).points_count S r t _ _ m u) ((z.problem S).expansion S r t _ _ m u)
    (z.problem S) z.positive

theorem scale_bound : z.scale S r t ≤ basis S r t n k * allowance m u := by
  apply Nat.mul_le_mul_right
  have hs : (z.problem S).actors.gens.length ≤ s ^ 2 := stabilizer_length S τ i
  have ht : (z.problem S).common.gens.length ≤ s ^ 2 := S.length
  have hr : (rows S τ i).rows.length = k := List.length_finRange
  unfold Input.baseSize basis
  rw [hr]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left hs _) ht) _) _

variable (c : Cells H k) (f : Replies R r t)

def solve : Cmd R r t (Answer H) :=
  .charge (rowSetup s k * t.measure R ^ r.operation)
    (.charge ((z.problem S).setup S r t (rows S τ i) (rows S τ i) m u)
      ((z.build S r t).plan.run S r t hd (rows S τ i) (rows S τ i) c))

theorem solve_exact (ht : ∀ j, ∃ g, τ.act i g = j) (hc : Compatible τ (entries c))
    (hv : Valid f (z.solve S r t hd c)) :
    Exact ((z.solve S r t hd c).run f) (Matches τ (entries c)) := by
  rw [← match_eq τ S.base.gens i _ hc]
  have he := distinct τ _ i S.base.generated ht
  exact (z.build S r t).plan.exact S r t hd f (rows S τ i) (rows S τ i) c
    ⟨he,he,common _ _ _,common _ _ _,hc.ternary,moves τ _ i S.base.generated ht _ hc⟩ hv

theorem solve_compact : Compact s ((z.solve S r t hd c).run f) :=
  (z.build S r t).plan.compact S r t hd f _ _ _

theorem solve_within (hw : basis S r t n k * allowance m u ≤ W) (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (z.solve S r t hd c)
      ⟨W ^ 43,W ^ 41,W ^ 26⟩ := by
  let y := z.problem S
  let a := rows S τ i
  let D := z.build S r t
  have h := valid_scale S r t hw
  have hr := Nat.pow_le_pow_left (Size.add h.two (Size.one (count S r t hw)) (Size.one h.one)) 2
  rw [← Nat.pow_mul] at hr
  have hu := Size.mul (Size.mul hr h.gens) (Size.one h.operation)
  have hl := (z.scale_bound S r t).trans hw
  have hy := y.validScale S r t a a m u
  have hi := D.plan.within S hy hd f D.bounded D.fits a a c
    (y.source_size S r t a a m u) (y.target_size S r t a a m u) hc
    (y.active S r t a a m u) (y.expansion S r t a a m u)
  have he := Size.plus hy.two (y.setup_le S r t a a m u) (le_refl (z.scale S r t ^ 41))
  apply Charges.raise _ (Size.plus h.two hu (he.trans (Nat.pow_le_pow_left hl 42)))
    (Nat.pow_le_pow_left hl 41) (Nat.pow_le_pow_left hl 26)
  exact Charges.charge _ (Charges.charge _ hi)

end Restriction

end GI.Tables.Label
