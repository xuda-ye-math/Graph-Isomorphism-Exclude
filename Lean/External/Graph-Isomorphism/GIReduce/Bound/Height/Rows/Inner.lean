module

public import GIReduce.Bound.Height.Rows.Local

@[expose] public section

/-!
# Detection by the inner image

A permutation from the aligned kernel is the identity on a row if
and only if it centralizes the image of the selected part on that
row. Consequently the local image acts faithfully by conjugation
on its normal inner subgroup.
-/

namespace GI.Faithful.Ordinary.Frame.RowSource

open Subgroup Function

variable {d : ℕ} {j : Internal d} {F : Frame j}
    (x : F.RowSource) (b : Bool) (r : x.Row b) (h : x.Contains b)

theorem inner_eq (v w : F.partPre (some b)) :
    x.inner b r h v = x.inner b r h w ↔
      ∀ a : x.Orbit b r, F.activeMap b a.val v = F.activeMap b a.val w := by
  simpa only [map_mul,map_inv,mul_inv_eq_one] using x.inner_iff b r h (v*w⁻¹)

theorem rowMap_centralizes (g : x.S) :
    x.rowMap b r g ∈ centralizer (x.core b r h : Set (x.P b r)) ↔
      ∀ a : x.Orbit b r, ∀ w : F.partPre (some b),
        F.activeMap b a.val (x.conjugate b g w) = F.activeMap b a.val w := by
  rw [mem_centralizer_iff]
  constructor
  · intro hc a w
    have ht := hc _ (show x.inner b r h w ∈ x.core b r h from ⟨w,rfl⟩)
    apply (x.inner_eq b r h _ _).mp _ a
    rw [x.inner_conjugate,mul_inv_eq_iff_eq_mul]
    exact ht.symm
  intro ht _ hy
  obtain ⟨w,rfl⟩ := hy
  have he := (x.inner_eq b r h (x.conjugate b g w) w).mpr (fun a => ht a w)
  rw [x.inner_conjugate,mul_inv_eq_iff_eq_mul] at he
  exact he.symm

theorem core_centralizer : centralizer (x.core b r h : Set (x.P b r)) = ⊥ := by
  apply bot_unique
  intro y hy
  obtain ⟨g,rfl⟩ := x.rowMap_onto b r y
  apply mem_bot.mpr
  apply (x.rowMap_ker b r g).mpr
  intro a
  exact F.fixedAt_of_read b g.val.val a.val fun w hw =>
    (x.rowMap_centralizes b r h g).mp hy a ⟨w,hw⟩

theorem row_faithful :
    Injective (MulAut.conjNormal : x.P b r →* MulAut (x.core b r h)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro g hg
  apply (x.core_centralizer b r h).le
  apply mem_centralizer_iff.mpr
  intro y hy
  have ht : g*y*g⁻¹ = y :=
    congrArg (fun e : MulAut (x.core b r h) => (e ⟨y,hy⟩).val) (MonoidHom.mem_ker.mp hg)
  exact (mul_inv_eq_iff_eq_mul.mp ht).symm

end GI.Faithful.Ordinary.Frame.RowSource
