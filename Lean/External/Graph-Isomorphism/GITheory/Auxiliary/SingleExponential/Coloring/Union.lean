module

public import GITheory.Auxiliary.SingleExponential.Coloring.Projection
public import GITheory.Auxiliary.SingleExponential.Coloring.Signs

@[expose] public section

/-!
# One oriented union records a product of signs

A sign on a union of disjoint invariant blocks is the product of the
restricted signs. Every product can therefore be tested with one bit per
letter. Eliminating the signs gives one match for the full sign tuple.
-/

namespace GI.Auxiliary.SingleExponential.Coloring.Towers

open Equiv GI.Position.Batches.Mixed

variable {X : Type*} [DecidableEq X] {J K : Subgroup (Perm X)}
  {b : Finset (Finset X)} (T : Towers J b)

def support (t : Finset T.Active) : Finset X := t.biUnion fun s => s.val.val

def parity (s : T.Active) : T.remaining →* ℤˣ := Perm.sign.comp (T.projection s.val)

theorem stable_union (g : T.remaining) (t : Finset T.Active) : Stable g.val (T.support t) := by
  intro x
  rw [support,Finset.mem_biUnion,Finset.mem_biUnion]
  exact ⟨fun ⟨s,hs,he⟩ => ⟨s,hs,(T.fixes s.val g x).mp he⟩,
    fun ⟨s,hs,he⟩ => ⟨s,hs,(T.fixes s.val g x).mpr he⟩⟩

theorem support_disjoint {i : T.Active} {t : Finset T.Active} (hi : i ∉ t) :
    Disjoint i.val.val (T.support t) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,hj,hx'⟩ := Finset.mem_biUnion.mp hy
  have he : i = j := Subtype.ext (Subtype.ext
    (T.separate _ i.val.property _ j.val.property _ hx hx'))
  exact hi (he.symm ▸ hj)

variable [Fintype X]

theorem parity_union (g : T.remaining) (t : Finset T.Active) :
    Perm.sign (mask g.val (T.support t) (T.stable_union g t)) = (∏ i ∈ t, T.parity i) g := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have hz : mask g.val (T.support ∅) (T.stable_union g ∅) = 1 :=
      Perm.ext fun _ => mask_out _ (by simp [support])
    rw [hz,map_one,Finset.prod_empty]
    rfl
  | @insert i t hi ih =>
    have hu : T.support (insert i t) = i.val.val ∪ T.support t := Finset.biUnion_insert
    have hs : i.val.val ⊆ T.support (insert i t) := by rw [hu]; exact Finset.subset_union_left
    have hd : T.support (insert i t) \ i.val.val = T.support t := by
      rw [hu,Finset.union_sdiff_cancel_left (T.support_disjoint hi)]
    have he : mask g.val (T.support (insert i t) \ i.val.val)
          (difference (T.stable_union g _) (T.fixes i.val g)) =
        mask g.val (T.support t) (T.stable_union g t) := by
      exact (show ∀ (s : Finset X) (h : Stable g.val s), s = T.support t →
        mask g.val s h = mask g.val (T.support t) (T.stable_union g t) by
        rintro _ _ rfl
        rfl) _ _ hd
    rw [split_mask _ (T.fixes i.val g) hs,he,map_mul,ih,mask,Perm.sign_ofSubtype,
      Finset.prod_insert hi]
    rfl

theorem match_signs (hK : K ≤ T.remaining) (h : Simulates T.remaining K (200*Fintype.card X))
    (g : T.remaining) :
    ∃ k : T.remaining, k.val ∈ K ∧ ∀ i : T.Active, T.parity i k = T.parity i g := by
  classical
  have hm (t : Finset T.Active) :
      ∃ k ∈ K.subgroupOf T.remaining, (∏ i ∈ t, T.parity i) k = (∏ i ∈ t, T.parity i) g := by
    obtain ⟨k,hk,hs⟩ := h (binary (T.support t)) (by rw [binary_cost]; omega) g.val g.property
    let l : T.remaining := ⟨k,hK hk⟩
    refine ⟨l,hk,?_⟩
    have he := T.parity_union (l⁻¹*g) t
    rw [map_mul,map_inv] at he
    exact inv_mul_eq_one.mp (he.symm.trans (binary_even hs))
  obtain ⟨k,hk,hs⟩ := match_all T.parity Finset.univ (fun t _ => hm t)
  exact ⟨k,hk,fun i => hs i (Finset.mem_univ i)⟩

end GI.Auxiliary.SingleExponential.Coloring.Towers
