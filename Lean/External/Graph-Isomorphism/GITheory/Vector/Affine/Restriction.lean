module

public import GITheory.Vector.Affine.Pieces

@[expose] public section

/-!
# Nonprincipal restriction to each individual factor

A principal restriction gives an affine fixed point. Conjugating
transports that fixed point to every other factor. The complement
argument then glues all those restrictions and contradicts the
nonprincipal hypothesis.
-/

namespace GI.Vector.Affine.System

open GI.FiniteAlgebra Subgroup

variable {F G V I : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {f : G → V} {M : Subgroup G} (S : System ρ f M I)
    (hc : ρ.Cocycle f)

include hc in
theorem conjugate {i : I} (ha : PrincipalOn ρ f (S.A i)) (j : I) :
    PrincipalOn ρ f (S.A j) := by
  obtain ⟨v,hv⟩ := ha
  obtain ⟨g,hg⟩ := S.transitive i j
  let σ := ρ.affine f hc
  refine ⟨-σ.act (-v) g,fun a ha => (principal_iff ρ f hc _ _).mpr ?_⟩
  have hi : g*a*g⁻¹ ∈ S.A i := by
    rw [S.moves i g,hg,← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right]
    exact ha
  have he : σ.act (-v) (g*a*g⁻¹) = -v := (principal_iff ρ f hc v _).mp (hv _ hi)
  rw [neg_neg]
  change σ.act (σ.act (-v) g) a = σ.act (-v) g
  rw [← σ.act_mul,show g*a = g*a*g⁻¹*g from (inv_mul_cancel_right _ _).symm,σ.act_mul,he]

variable [Finite V] [Finite I] [M.Normal] (hs : ρ.Simple) (hm : NoFixed ρ M)
    (hn : ¬ Principal ρ f)

include hc hs hm hn in
theorem restriction (i : I) : ¬ PrincipalOn ρ f (S.A i) := by
  intro hi
  classical
  let _ := Fintype.ofFinite I
  have h (s : Finset I) : PrincipalOn ρ f (s.sup S.A) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact ⟨0,fun g hg => by rw [mem_bot.mp hg,map_zero,sub_zero,ρ.cocycle_one f hc]⟩
    | @insert j s hj ih =>
      have hle : s.sup S.A ≤ rest S.A j :=
        Finset.sup_le fun k hk => S.outside (fun e => hj (e ▸ hk))
      rw [Finset.sup_insert,sup_comm]
      exact glue hc ((S.comm j).right hle).flip (S.factors hs j) ih (S.conjugate hc hi j)
  apply hn
  apply normal ρ f hc M hm
  simpa only [Finset.sup_eq_iSup,Finset.mem_univ,iSup_true,S.together] using h Finset.univ

end GI.Vector.Affine.System
