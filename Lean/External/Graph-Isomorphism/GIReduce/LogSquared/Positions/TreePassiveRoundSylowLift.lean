module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSylowPart

@[expose] public section

/-!
# Remove a central ambiguity from the primary image of a commutator with a perfect group
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup
variable {B X : Type} [Group B] [Group X] {p : ℕ} [Fact p.Prime]
    (D : Subgroup B) (S : Sylow p D)

variable [Finite B] (f : B →* X)

theorem sylowPart_normal [D.Normal] (h : IsPGroup p (D.map f))
    (hc : D ⊓ f.ker ≤ center B) : (sylowPart D S).Normal := by
  constructor
  intro x hx g
  let c := (MulAut.conj g).toMonoidHom
  have hy : (sylowPart D S).map c ≤ D := by
    rintro _ ⟨u,hu,rfl⟩
    exact Subgroup.Normal.conj_mem (self := ‹D.Normal›) u
      (map_subtype_le _ hu) g
  exact sylowPart_max D S f h hc _ hy ((sylowPart_primary D S).map c)
    (mem_map_of_mem c hx)

omit [Fact p.Prime] [Finite B] in
theorem perfect_commutator (F R : Subgroup B) [Group.IsPerfect F]
    (hc : ⁅F,R⁆ ≤ center B) : ⁅F,R⁆ = ⊥ := by
  conv_lhs => lhs; rw [← commutator_eq_self (H := F)]
  apply commutator_commutator_eq_bot_of_rotate
  · exact commutator_eq_bot_iff_le_centralizer.mpr
      (fun x hx => mem_centralizer_iff.mpr fun y _ => mem_center_iff.mp (hc hx) y)
  rw [commutator_comm R]
  exact commutator_eq_bot_iff_le_centralizer.mpr
    (fun x hx => mem_centralizer_iff.mpr fun y _ => mem_center_iff.mp (hc hx) y)

theorem primary_commutator (F R : Subgroup B) [F.Normal] [R.Normal] [Group.IsPerfect F]
    (h : IsPGroup p (⁅F,R⁆.map f)) (hc : ⁅F,R⁆ ⊓ f.ker ≤ center B) :
    IsPGroup p ↥(⁅F,R⁆ : Subgroup B) := by
  let K := ⁅F,R⁆
  let Y : Sylow p K := Sylow.nonempty.some
  let U := sylowPart K Y
  let _ : U.Normal := sylowPart_normal K Y f h hc
  let q := QuotientGroup.mk' U
  have hz : K.map q ≤ center (B ⧸ U) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hyx⟩ := sylowPart_fill K Y f h hc x hx
    have he : q y = 1 := MonoidHom.mem_ker.mp (by rw [QuotientGroup.ker_mk']; exact hy)
    apply mem_center_iff.mpr
    intro z
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective U z
    have hh := congrArg q (mem_center_iff.mp hyx z)
    simp only [map_mul,map_inv,he,inv_one,one_mul] at hh
    exact hh
  have _ : Group.IsPerfect (F.map q) := Group.IsPerfect.map _
  have hu : K.map q = ⊥ := by
    unfold K at *
    rw [map_commutator] at hz ⊢
    exact perfect_commutator _ _ hz
  have hs := (Subgroup.map_eq_bot_iff _).mp hu
  rw [QuotientGroup.ker_mk'] at hs
  exact (sylowPart_primary K Y).to_le hs

end Passive

end Mixed
end GI.LogSquared.Positions
end

