module

public import GIMachine.First.Quartic.Projection.Inflation.Plan.Slice
public import GIMachine.First.Affine.Refine.Cosets.Rounds
public import GIMachine.First.Affine.Chart.Seed.Stages

@[expose] public section

/-!
# A bounded width test on any normal interval

The regular quotient action uses representatives in the original
permutation group. Once the capped traversal overflows, the factor
is too large for a listing. A saturated traversal gives its exact order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Plan

open Formula Image GI.Faithful GI.Faithful.Layer GI.Tables.Fixed
open Affine.Chart.Seed

section Size

variable {d : ℕ} {J : TopBase d} (B U : Slice J)

def limitedReps (cap : ℕ) :=
  letI := B.membership
  limited (Transversal.right B.group) 1 U.gens cap cap

theorem limited_iff (h : B.group ≤ U.group) (cap : ℕ) :
    (limitedReps B U cap).length ≠ 0 ↔ B.width U ≤ cap := by
  let := B.membership
  rw [limitedReps, limited_ne, B.width_eq U h]
  constructor
  · intro hs
    let n := Nat.card (B.factor U)
    let z : Transversal B.group U.group := Transversal.build U.gens U.generated n le_rfl
    exact z.length.symm.le.trans
      (Affine.Refine.Cosets.saturated (Transversal.right B.group) 1 U.gens cap n hs)
  · intro hs
    exact (Transversal.list_length (B := B.group) U.gens U.generated cap).trans hs

theorem same (g t : J.cover.group) :
    J.cover.group.subtype g * (J.cover.group.subtype t)⁻¹ ∈
      listGroup (B.gens.map J.cover.group.subtype) ↔
    (Transversal.right B.group).act 1 g = (Transversal.right B.group).act 1 t := by
  rw [← map_inv, ← map_mul, listGroup_map, Subgroup.mem_map_iff_mem
    J.cover.group.subtype_injective, B.generated, Transversal.right_one,
    Transversal.right_one, ← div_eq_mul_inv]
  exact QuotientGroup.eq_iff_div_mem.symm

end Size

variable {α : Type} {Γ : Context α} {d cap : α → ℕ} {J : ∀ a, TopBase (d a)}
    {B U : ∀ a, Slice (J a)}

theorem compareImages (hn : Num Γ (fun a => (J a).degree)) (hb : Given Γ B) :
    Affine.Chart.Seed.Matches Γ (fun a => Transversal.right (B a).group) (fun _ => 1)
      (fun a => (J a).cover.group.subtype) := by
  intro β Δ e r hr g t hg ht
  have hd := hn.pull e r hr
  have hl : Given Δ (fun z => B (e z)) := Word.pull hb e r hr
  apply (hl.member (hg.mul (ht.inv hd) hd) hd).congr
  intro z
  exact congrArg bit (propext (same (B (e z)) (g z) (t z)))

theorem limited_word (hn : Num Γ (fun a => (J a).degree))
    (hb : Given Γ B) (hu : Given Γ U) (hc : Num Γ cap) :
    PermList Γ (fun a => (limitedReps (B a) (U a) (cap a)).map
      (J a).cover.group.subtype) := by
  let : ∀ a, DecidablePred (· ∈ (B a).group) := fun a => (B a).membership
  exact Affine.Chart.Seed.limited_word (fun a => Transversal.right (B a).group)
    (fun _ => 1) (fun a => (J a).cover.group.subtype) (fun a => (U a).gens)
    hn hc hc hu (compareImages hn hb)

theorem width_test (hn : Num Γ (fun a => (J a).degree))
    (hb : Given Γ B) (hu : Given Γ U) (hle : ∀ a, (B a).group ≤ (U a).group)
    (hc : Num Γ cap) :
    Num Γ (fun a => bit ((B a).width (U a) ≤ cap a)) := by
  have hw := limited_word hn hb hu hc
  apply (bit_not (bit_isZero hw.count)).congr
  intro a
  rw [List.length_map]
  exact congrArg bit (propext (limited_iff (B a) (U a) (hle a) (cap a)))

theorem limited_size {D : ℕ} {K : TopBase D} (L V : Slice K)
    (le : L.group ≤ V.group) {c : ℕ} (hs : L.width V ≤ c) :
    (limitedReps L V c).length = L.width V := by
  let := L.membership
  rw [L.width_eq V le] at hs ⊢
  let z : Transversal L.group V.group := Transversal.build V.gens V.generated c hs
  have he : (Sift.stages (Transversal.right L.group) 1 V.gens c).length ≤ c :=
    z.length.le.trans hs
  rw [limitedReps, limited_eq _ _ _ _ _ he]
  exact z.length

theorem width_num (hn : Num Γ (fun a => (J a).degree))
    (hb : Given Γ B) (hu : Given Γ U) (hle : ∀ a, (B a).group ≤ (U a).group)
    (hc : Num Γ cap) (hs : ∀ a, (B a).width (U a) ≤ cap a) :
    Num Γ (fun a => (B a).width (U a)) := by
  apply (limited_word hn hb hu hc).count.congr
  intro a
  exact (List.length_map _).trans (limited_size (B a) (U a) (hle a) (hs a))

end GI.RAM.First.Quartic.Inflation.Plan
