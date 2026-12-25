module

public import GITheory.Vector.Affine.Residual

@[expose] public section

/-!
# The local centralizer acts trivially on the affine component

Any normal subgroup of the label stabilizer that commutes with
the selected factor in the affine image is killed by both parts
of the quotient action. This applies to the kernel of conjugation
on the corresponding simple group.
-/

namespace GI.Vector.Affine.System

open GI.FiniteAlgebra Subgroup

variable {F G V I : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {f : G → V} {B M : Subgroup G}
    (S : System ρ f M I) (i : I) [Finite V] [Finite I] [Finite G] [M.Normal]
    (hs : ρ.Simple) (hc : ρ.Cocycle f) (hm : NoFixed ρ M) (hn : ¬ Principal ρ f)
    (hb : Silent ρ f B) (hp : S.A i ≤ ⁅S.A i,S.A i⁆ ⊔ B)

include hs hc hm hn hb hp

theorem central (C : Subgroup (S.localGroup i)) [C.Normal]
    (h : CommuteOn ρ f (S.A i) (C.map (S.localGroup i).subtype)) :
    Silent (S.localLinear i) (S.localOffset i) C := by
  have : Finite (S.Component i) :=
    Finite.of_surjective _ (S.window i).mkQ_surjective
  have he := S.local_commutes i h
  have h₁ := S.local_cocycle i hc
  have h₂ := S.local_simple i hs hc hm hn
  have hkill : Kills (S.localLinear i) C := by
    by_contra ha
    exact S.local_nonprincipal i hs hc hm hn hb hp
      (commuting h₁ he (semisimple_normal h₂ C) (noFixed h₂ ha))
  refine ⟨hkill,fun g hg => S.local_noFixed i hs hc hm hn _ ?_⟩
  intro a ha
  have ht := he.equation h₁ ha hg
  rw [hkill g hg,sub_self] at ht
  exact sub_eq_zero.mp ht

theorem central_ker {Y : Type*} [Group Y] (φ : S.localGroup i →* Y)
    (h : CommuteOn ρ f (S.A i) (φ.ker.map (S.localGroup i).subtype)) :
    φ.ker ≤ ((S.localLinear i).affine (S.localOffset i) (S.local_cocycle i hc)).toPerm.ker := by
  have hv := S.central i hs hc hm hn hb hp φ.ker h
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply Equiv.Perm.ext
  intro v
  change (S.localLinear i).act g⁻¹ v + S.localOffset i g⁻¹ = v
  rw [hv.1 _ (φ.ker.inv_mem hg),hv.2 _ (φ.ker.inv_mem hg),add_zero]

end GI.Vector.Affine.System
