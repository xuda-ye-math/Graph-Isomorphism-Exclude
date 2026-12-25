module

public import GITheory.Group.Height.Outer.Wilson.Kernel.Scalar
public import GITheory.Group.Height.Outer.Wilson.Kernel.Recognition

@[expose] public section

/-!
# The third derived subgroup of the permutation kernel

An automorphism fixing the first parameter fixes every square, hence
the entire second layer. Its remaining action on a root group is a
translation along each fiber. Such translations commute even though
the root group can be nonabelian.
-/

namespace GI.Wilson.RootData

open GI.Geck.Bruhat

variable {G I F B : Type*} [Group G] [Field F] [CharP F 2] [Finite F] [Group B]
    {H : Subgroup G} {X : I → Subgroup G} {τ : F ≃+* F}
    (w : RootData H X τ) (ρ : B →* MulAut G)
    (hx : ∀ b i, (X i).map (ρ b).toMonoidHom = X i)
    (ht : ∀ b, H.map (ρ b).toMonoidHom = H)

section Action

include w hx ht

theorem derived_second (i : I) (u : B) (hu : u ∈ Subgroup.derivedSeries B 2) (b : F) :
    ρ u (w.x i 0 b) = w.x i 0 b := by
  obtain ⟨a,ha⟩ := w.square_hit i b
  obtain ⟨d,hd⟩ := w.derived_lift ρ hx ht i u hu a 0
  rw [← ha,map_pow,hd,w.square,w.square]

theorem derived_translation (i : I) (u : B) (hu : u ∈ Subgroup.derivedSeries B 2) (a : F) :
    ∃ d, ∀ b, ρ u (w.x i a b) = w.x i a (d+b) := by
  obtain ⟨d,hd⟩ := w.derived_lift ρ hx ht i u hu a 0
  refine ⟨d,fun b => ?_⟩
  rw [← w.split i a b,map_mul,hd,w.derived_second ρ hx ht i u hu,
    w.mul,add_zero,map_zero,mul_zero,add_zero]

theorem derived_commute (gen : (⨆ i, X i) = ⊤)
    {u v : B} (hu : u ∈ Subgroup.derivedSeries B 2) (hv : v ∈ Subgroup.derivedSeries B 2) :
    ρ (u*v) = ρ (v*u) := by
  let L := (ρ (u*v)).toMonoidHom.eqLocus (ρ (v*u)).toMonoidHom
  have hl : (⨆ i, X i) ≤ L := by
    refine iSup_le fun i g hg => ?_
    obtain ⟨a,b,rfl⟩ := (w.mem i g).mp hg
    obtain ⟨c,hc⟩ := w.derived_translation ρ hx ht i u hu a
    obtain ⟨d,hd⟩ := w.derived_translation ρ hx ht i v hv a
    change ρ (u*v) (w.x i a b) = ρ (v*u) (w.x i a b)
    rw [map_mul,map_mul,MulAut.mul_apply,MulAut.mul_apply,hd,hc,hc,hd,add_left_comm c d]
  rw [gen] at hl
  exact MulEquiv.ext fun g => hl (Subgroup.mem_top g)

theorem derived_three (hi : Function.Injective ρ) (gen : (⨆ i, X i) = ⊤) :
    Subgroup.derivedSeries B 3 = ⊥ := by
  rw [Subgroup.derivedSeries_succ,Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro u hu
  exact Subgroup.mem_centralizer_iff.mpr fun _ hv =>
    hi (w.derived_commute ρ hx ht gen hv hu)

end Action

include w in
theorem kernel_three {A : Subgroup (MulAut G)} (p : PermutesRoots A X)
    (hs : ∀ a : A, H.map a.val.toMonoidHom = H) (gen : (⨆ i, X i) = ⊤) :
    Subgroup.derivedSeries p.permutation.ker 3 = ⊥ :=
  w.derived_three (A.subtype.comp p.permutation.ker.subtype)
    (fun a => (p.mem_kernel a.val).mp a.property) (fun a => hs a.val)
    (A.subtype_injective.comp p.permutation.ker.subtype_injective) gen

end GI.Wilson.RootData
