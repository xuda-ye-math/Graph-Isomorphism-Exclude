module

public import GIReduce.Bound.Height.Track

@[expose] public section

/-!
# Stopping at the first trivial residual

The cover has degree n. The unconditional permutation mass bound
supplies a linear fuel bound. The algorithm stops as soon as the
computed generators lie in the denominator. At positive height the
preceding entry gives the characteristic witness with a strict drop.
-/

namespace GI.Height.Compute

open Service Function Subgroup Vector.Affine.Search

variable {G H X : Type} [Group G] [Group H] [Finite H]

structure Run (π : G →* H) (n : ℕ) where
  levels : ℕ
  exact_height : levels = height H
  track : Track π n levels

namespace Run

variable {π : G →* H} {n : ℕ} (r : Run π n) (hπ : Surjective π)

def witness := r.track.entry (r.levels - 1)

theorem witness_group :
    r.witness.group = (residual (height H - 1) H).comap π := by
  rw [witness,r.track.valid _ (Nat.sub_le _ _),r.exact_height]

include hπ in
theorem witness_image :
    r.witness.group.map π = residual (height H - 1) H := by
  rw [r.witness_group,map_comap_eq_self_of_surjective hπ]

include hπ in
theorem strong [Nontrivial H] :
    let F := r.witness.group.map π
    let _ : F.Normal := r.witness.normal.map π hπ
    F.Characteristic ∧ F ≠ ⊥ ∧ Witness (r.levels - 1) F ∧ height (H ⧸ F) < r.levels := by
  have aux : ∀ (F : Subgroup H) (_ : F.Normal), F = residual (height H - 1) H →
      F.Characteristic ∧ F ≠ ⊥ ∧ Witness (height H - 1) F ∧ height (H ⧸ F) < height H := by
    rintro _ _ rfl
    exact residual.last H
  rw [r.exact_height]
  exact aux _ _ (r.witness_image hπ)

variable [Fintype X] [DecidableEq X] [DecidableEq G]
    (a : Pricer) (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (K : Node G (Fintype.card X)) (hK : K.group = π.ker)

omit [DecidableEq X] [DecidableEq G] in
include hπ hK in
theorem done {j : ℕ} (r : Track π (Fintype.card X) j) :
    (r.entry j).group ≤ K.group ↔ height H ≤ j := by
  rw [r.valid _ le_rfl,hK,← residual.ends]
  constructor
  · intro h
    exact (map_comap_eq_self_of_surjective hπ _).symm.trans ((Subgroup.map_eq_bot_iff _).mpr h)
  intro h
  rw [h]
  exact le_rfl

def loop (k j : ℕ) (r : Track π (Fintype.card X) j)
    (lo : j ≤ height H) (hi : height H ≤ j+k) : Run π (Fintype.card X) := by
  cases k with
  | zero => exact ⟨j,le_antisymm lo hi,r⟩
  | succ k =>
    letI := (r.entry j).included D K
    if he : (r.entry j).group ≤ K.group then
      exact ⟨j,le_antisymm lo ((done hπ K hK r).mp he),r⟩
    else
      have hlt : j < height H := lt_of_not_ge (mt (done hπ K hK r).mpr he)
      exact loop k (j+1) (r.advance a D hπ K hK) hlt (by omega)

omit [DecidableEq X] [DecidableEq G] in
include hπ D in
theorem fuel : height H ≤ 256 * multiplier * Fintype.card X := by
  have : Finite G := Finite.of_injective _ D.faithful
  have h := ((At.permutation D.ρ.toPerm.range).equiv
    (MonoidHom.ofInjective D.faithful).symm).image π hπ
  rw [Nat.card_eq_fintype_card] at h
  exact height.le_iff.mpr h

def compute : Run π (Fintype.card X) :=
  loop hπ a D K hK (256 * multiplier * Fintype.card X) 0 (Track.start D s hs π)
    (Nat.zero_le _) (by rw [zero_add]; exact fuel hπ D)

end Run
end GI.Height.Compute

