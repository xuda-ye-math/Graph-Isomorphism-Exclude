module

public import GITheory.Auxiliary.SingleExponential.Coloring.Diagonal
public import GITheory.Auxiliary.SingleExponential.Coloring.Union

@[expose] public section

/-!
# Universal separation by linearly encoded oriented colorings

Match signs on all remaining blocks, then use ordered pairs to correct
all even projections. The block induction uses the strict halving of
degree. The chosen cost bound is uniform over all subgroups, including
intransitive groups and groups with fixed letters.
-/

namespace GI.Auxiliary.SingleExponential.Coloring

open Equiv

namespace Towers

variable {X : Type*} [DecidableEq X] {J K : Subgroup (Perm X)}
  {b : Finset (Finset X)} (T : Towers J b)

theorem faithful (u v : T.remaining)
    (h : ∀ i : T.Active, T.projection i.val u = T.projection i.val v) : u = v := by
  suffices he : u⁻¹*v = 1 from inv_mul_eq_one.mp he
  let g := u⁻¹*v
  apply Subtype.ext
  apply Perm.ext
  intro x
  change g.val x = x
  by_contra hx
  obtain ⟨s,hs,hxs⟩ := T.covers g.val (T.kernel_le (T.remaining_le g.property)) x hx
  let t : b := ⟨s,hs⟩
  have hn : T.projection t g ≠ 1 := fun e =>
    hx (congrArg Subtype.val (DFunLike.congr_fun e (⟨x,hxs⟩ : s)))
  have ha : (T.projection t).range ≠ ⊥ := fun e =>
    hn (Subgroup.mem_bot.mp (e ▸ (show T.projection t g ∈ (T.projection t).range from ⟨g,rfl⟩)))
  apply hn
  unfold g
  rw [map_mul,map_inv,show T.projection t u = T.projection t v from h ⟨t,ha⟩,inv_mul_cancel]

variable [Fintype X]

theorem even (hK : K ≤ T.remaining) (h : Simulates T.remaining K (200*Fintype.card X))
    (g : T.remaining) (hg : ∀ i : T.Active, T.parity i g = 1) : g.val ∈ K := by
  let a := fun i : T.Active => (T.projection i.val).comp (Subgroup.inclusion hK)
  have hp (i j : T.Active) (x : i.val.val) (y : j.val.val) :
      ∃ k, a i k x = T.projection i.val g x ∧ a j k y = T.projection j.val g y := by
    obtain ⟨k,hk,hx,hy⟩ := h.pair (by omega) g.property x.val y.val
    exact ⟨⟨k,hk⟩,Subtype.ext hx,Subtype.ext hy⟩
  obtain ⟨k,hk⟩ := correct_even (B := fun i : T.Active => i.val.val) a
    (fun i => (show 7 ≤ 1024 by decide).trans (T.active_size i)) (T.projected hK h)
    (fun i => T.projection i.val g) hg hp
  have he := T.faithful (Subgroup.inclusion hK k) g hk
  rw [← he]
  exact k.property

theorem contained (hK : K ≤ T.remaining) (h : Simulates T.remaining K (200*Fintype.card X)) :
    T.remaining ≤ K := by
  intro g hg
  let u : T.remaining := ⟨g,hg⟩
  obtain ⟨k,hk,he⟩ := T.match_signs hK h u
  have hm := T.even hK h (k⁻¹*u) (fun i => by rw [map_mul,map_inv,he,inv_mul_cancel])
  change k.val⁻¹*g ∈ K at hm
  simpa using K.mul_mem hk hm

include T in
theorem step (hK : K ≤ J) (h : Simulates J K (2000*Fintype.card X)) (ih : Detects b) :
    J ≤ K := by
  have hb := T.bottom hK h ih
  obtain ⟨hr,hc⟩ := T.cut inf_le_right hb
  exact T.complete hK h ih ((hc ((T.contained inf_le_right hr).trans inf_le_left)).trans inf_le_left)

end Towers

universe u

theorem detects (X : Type u) [Fintype X] [DecidableEq X] : Detects X := by
  let P (n : ℕ) := ∀ Y : Type u, ∀ [Fintype Y] [DecidableEq Y], Fintype.card Y = n → Detects Y
  suffices h : ∀ n, P n from h _ X rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y inst _ hn J K hK h
    by_cases he : n = 0
    · have hi : IsEmpty Y := Fintype.card_eq_zero_iff.mp (hn.trans he)
      intro g _
      rw [Subsingleton.elim g 1]
      exact K.one_mem
    obtain ⟨b,T⟩ := towers J
    exact T.step hK h (ih (Fintype.card b) (by have := T.half; omega) b rfl)

theorem separate {X : Type*} [Fintype X] [DecidableEq X] {J K : Subgroup (Perm X)}
    (h : K < J) : ∃ c : Cheap X (2000*Fintype.card X),
      ∃ g ∈ J, ∀ k ∈ K, k⁻¹*g ∉ oriented c.val := by
  by_contra! hn
  exact h.not_ge (detects X J K h.le fun c hc g hg => hn ⟨c,hc⟩ g hg)

end GI.Auxiliary.SingleExponential.Coloring
