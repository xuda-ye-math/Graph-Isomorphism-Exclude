module

public import GIReduce.Table.Label.Policy

@[expose] public section

/-!
# Sparse label algorithm with an explicit input bound

The factor 2^(3m + 3u) covers either local policy, where m is the
cluster count. The initial size counts the existing packet, the price
of a group operation, the two permutation degrees, all generator names,
and both lists. Setup pays one polynomial allowance per active point
for subgroup construction. No matching oracle is used to build the
scheme. All issued intersections use the original ambient group.
-/

namespace GI.Tables.Label.Input

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d n m u : ℕ}
    {R : Numbered d s G} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {A : Finset (Fin n)} {M K T : Subgroup H} {p : Layer ρ σ}
    (S : Scope R H) (r : Rates) (t : Tables.Input G)
    (z : Input ρ A M K T) (L : Side H I) (B : Side H J)

def baseSize :=
  16 + t.measure R + t.measure R ^ r.operation + s ^ 2 + n + S.gens.length +
    z.actors.gens.length + z.common.gens.length + L.rows.length + B.rows.length

def scale (m u : ℕ) := z.baseSize S r t L B * allowance m u

theorem lower (m u : ℕ) : z.baseSize S r t L B ≤ z.scale S r t L B m u :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))

theorem expansion (m u : ℕ) : allowance m u ≤ z.scale S r t L B m u :=
  Nat.le_mul_of_pos_left _ (by unfold baseSize; omega)

theorem validScale (m u : ℕ) : Scale R r t (z.scale S r t L B m u) := by
  have hl := z.lower S r t L B m u
  constructor <;> apply le_trans _ hl <;> unfold baseSize <;> omega

theorem degree (m u : ℕ) : s ^ 2 ≤ z.scale S r t L B m u :=
  le_trans (by unfold baseSize; omega) (z.lower S r t L B m u)

theorem points_count (m u : ℕ) : n ≤ z.scale S r t L B m u :=
  le_trans (by unfold baseSize; omega) (z.lower S r t L B m u)

theorem active (m u : ℕ) : A.card ≤ z.scale S r t L B m u :=
  ((Finset.card_le_univ A).trans (Fintype.card_fin n).le).trans (z.points_count S r t L B m u)

theorem source_size (m u : ℕ) : L.rows.length * allowance m u ≤ z.scale S r t L B m u :=
  Nat.mul_le_mul_right _ (by unfold baseSize; omega)

theorem target_size (m u : ℕ) : B.rows.length * allowance m u ≤ z.scale S r t L B m u :=
  Nat.mul_le_mul_right _ (by unfold baseSize; omega)

variable (mode : Policy p u) (ha : 1 ≤ A.card)

def build : Built M K d (z.scale S r t L B m u) A.card (allowance m u) :=
  mode.build (z.degree S r t L B m u) (z.points_count S r t L B m u)
    (z.expansion S r t L B m u) S z ha

def setup (m u : ℕ) :=
  (A.card + 1) * z.scale S r t L B m u ^ 30 * t.measure R ^ r.operation

theorem setup_le (m u : ℕ) :
    z.setup S r t L B m u ≤ z.scale S r t L B m u ^ 33 := by
  have h := z.validScale S r t L B m u
  have he := Size.add h.two (Size.one (z.active S r t L B m u)) (Size.one h.one)
  exact Size.mul (Size.mul he le_rfl) (Size.one h.operation)

variable [DecidableEq I] [DecidableEq J] (hd : 1 ≤ d) (c : Grid H I J)

def solve : Cmd R r t (Answer H) :=
  .charge (z.setup S r t L B m u) ((z.build S r t L B mode ha).plan.run S r t hd L B c)

variable (f : Replies R r t)

theorem solve_exact (h : Sound M K L B (values c))
    (hv : Valid f (z.solve S r t L B mode ha hd c)) :
    Exact ((z.solve S r t L B mode ha hd c).run f) (Match L B (values c)) :=
  (z.build S r t L B mode ha).plan.exact S r t hd f L B c h hv

theorem solve_compact : Compact s ((z.solve S r t L B mode ha hd c).run f) :=
  (z.build S r t L B mode ha).plan.compact S r t hd f _ _ _

theorem solve_within (hc : Small s c) :
    let W := z.scale S r t L B m u
    Query.Within (fun q => q.val.measure R) f (z.solve S r t L B mode ha hd c)
      ⟨W ^ 42, W ^ 41, W ^ 26⟩ := by
  let D := z.build S r t L B mode ha
  let W := z.scale S r t L B m u
  have h := z.validScale S r t L B m u
  have hi := D.plan.within S h hd f D.bounded D.fits L B c
    (z.source_size S r t L B m u) (z.target_size S r t L B m u) hc
    (z.active S r t L B m u) (z.expansion S r t L B m u)
  exact Charges.raise (Charges.charge _ hi)
    (Size.plus h.two (z.setup_le S r t L B m u) (le_refl (W ^ 41))) le_rfl le_rfl

end GI.Tables.Label.Input
