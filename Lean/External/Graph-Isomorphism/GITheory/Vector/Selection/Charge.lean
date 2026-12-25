module

public import GITheory.Vector.Selection.Site

@[expose] public section

/-!
# The order charged at one parent

A parent of arity at most d uses the subset count, with no change to
the reserve. At a larger parent charge the loss in its local permutation
image between the two subgroups. The child need only stabilize the batch
containing the selected set, even if the selected set itself moves.
-/

noncomputable section

namespace GI.Selection

open GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq X] {ρ : RightAction G X}

namespace Site

variable (v : Site ρ) (d : ℕ) (K J : Subgroup G)

abbrev image (K : Subgroup G) := (v.localGroup K).map v.moves.toPerm

def reserve := if d < v.arity then Nat.card (v.image K) else 1

omit [DecidableEq X] in
theorem reserve_mono (hle : J ≤ K) : v.reserve d J ≤ v.reserve d K := by
  rw [reserve,reserve]
  split
  · exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective
      (Subgroup.map_mono (Subgroup.comap_mono hle)))
  · exact le_rfl

omit [DecidableEq X] in
theorem reserve_pos : 0 < v.reserve d K := by
  rw [reserve]
  split
  · exact Nat.card_pos
  · decide

def quota (d b : ℕ) := (choices (List.finRange d) b).length

theorem quota_mono {a b d : ℕ} (h : a ≤ d) : quota a b ≤ quota d b := by
  let f : Finset (Fin a) → Finset (Fin d) := fun S => S.map (Fin.castLEEmb h)
  have hh : (choices (List.finRange a) b).map f ⊆ choices (List.finRange d) b := by
    intro S hs
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hs
    rw [mem_choices _ List.mem_finRange] at hu ⊢
    exact (Finset.card_map _).le.trans hu
  have hn : Function.Injective f := Finset.map_injective _
  simpa only [quota,List.length_map] using
    List.Nodup.length_le_of_subset ((choices_nodup (List.nodup_finRange a) b).map hn) hh

theorem quota_pos (d b : ℕ) : 0 < quota d b :=
  List.length_pos_of_mem ((mem_choices (List.finRange d) List.mem_finRange
    (s := ∅) (k := b)).mpr (by simp))

variable [Finite G] {E F B : Finset X} {b : ℕ}

theorem local_charge (hle : J ≤ K) (he : Stable ρ K E) (hf : v.Realizes E F b)
    (hb : Stable ρ J B) (hs : F ⊆ B) :
    volume v.localAction (v.localGroup K) F * v.reserve d J ≤
      quota d b * 2^B.card * v.reserve d K := by
  by_cases h : d < v.arity
  · rw [reserve,reserve,ite_eq_left h,ite_eq_left h]
    have hr := volume_shrink v.localAction (v.localGroup K) (v.localGroup J) F
      (Subgroup.comap_mono hle) v.moves.toPerm (v.local_eq E he hf)
    apply hr.trans
    apply Nat.mul_le_mul_right
    have hu := volume_under (ρ.comap v.stab.subtype) (v.localGroup J) B F hs
      (fun g hg => hb g.val hg)
    exact hu.trans (Nat.le_mul_of_pos_left _ (quota_pos d b))
  · rw [reserve,reserve,ite_eq_right h,ite_eq_right h,mul_one,mul_one]
    exact ((v.short_orbit E he hf).trans (quota_mono (le_of_not_gt h))).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

theorem charge (hle : J ≤ K) (he : Stable ρ K E) (hf : v.Realizes E F b)
    (hb : Stable ρ J B) (hs : F ⊆ B) :
    volume (action ρ) K F * v.reserve d J ≤
      v.stab.index * (quota d b * 2^B.card) * v.reserve d K := by
  apply (Nat.mul_le_mul_right _ (volume_stabilizer (action ρ) K v.stab F)).trans
  rw [Nat.mul_assoc,Nat.mul_assoc v.stab.index]
  exact Nat.mul_le_mul_left _ (v.local_charge d K J hle he hf hb hs)

end Site
end GI.Selection
