module

public import GIReduce.Vector.Affine.Principal.LayerSearch
public import GIReduce.Vector.Affine.Factors.Generators
public import GITheory.Vector.Affine.Principal.LiftCommutation

@[expose] public section

/-!
# Central simple algebras for the lifted factors

Distinct perfect factors commute already in the original linear image.
An element of the center of a factor algebra therefore commutes with
the entire layer. This identifies the center with the original field.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace PerfectLayer

open Subgroup

variable {K : N.NormalNode} (u : N.PerfectLayer K)

abbrev U : Subgroup N.G := u.w.U
abbrev B : Subgroup N.G := u.w.B
abbrev Index := u.w.Index
abbrev lift (i : u.Index) : Subgroup N.G := u.w.lift i
instance normalB : u.B.Normal := u.w.lower.normal
instance normalU : u.U.Normal := u.w.upper.normal
abbrev quotient : N.G →* N.G ⧸ u.B := QuotientGroup.mk' u.B

theorem silent (g : N.G) (hg : g ∈ u.B) : g ∈ N.Scalars :=
  (N.adjointFrame.action.left_eq_one _).mpr (u.w.silent.1 g hg)

theorem scalar_lower (g : N.G) (hg : g ∈ u.quotient.ker) (x : N.G) :
    N.action.left g * N.action.left x = N.action.left x * N.action.left g :=
  (N.action.central_iff g).mp (u.silent g ((QuotientGroup.ker_mk' _).le hg)) x

theorem image_perfect (i : u.Index) : Group.IsPerfect ((u.lift i).map u.quotient) := by
  change Group.IsPerfect ((u.w.lift i).map u.w.q)
  rw [u.w.lift_image,Job.Seed.image]
  exact Group.IsPerfect.map _

theorem lifts_commute (i j : u.Index) (hne : i ≠ j)
    (g : N.G) (hg : g ∈ u.lift i) (k : N.G) (hk : k ∈ u.lift j) :
    N.action.act g * N.action.act k = N.action.act k * N.action.act g := by
  have := u.image_perfect j
  have hc (a : N.G) (ha : a ∈ u.lift j) :
      u.quotient g⁻¹ * u.quotient a = u.quotient a * u.quotient g⁻¹ :=
    (Subgroup.mem_centralizer_iff.mp (u.w.centralizes hne
      (show u.w.q g⁻¹ ∈ u.w.image i from (u.lift i).inv_mem hg)) _ ha).symm
  have he := Slots.perfect_commutes N.action.left u.quotient (u.lift j) g⁻¹
    u.scalar_lower hc k⁻¹ ((u.lift j).inv_mem hk)
  apply LinearMap.ext
  intro v
  simpa only [mul_apply_eq_comp,N.action.left_apply,inv_inv,mul_apply_eq_comp]
    using DFunLike.congr_fun he v

variable (he : IsField (N.action.intertwiners ⊤))

include he in
theorem lift_center (i : u.Index) :
    N.action.layerCenter (u.lift i) = N.action.intertwiners ⊤ := by
  refine le_antisymm ?_ (N.action.layer_center_contains _ he)
  intro T ht
  obtain ⟨ha,hc⟩ := (N.action.layer_center_iff _ _).mp ht
  have hl : u.U ≤ N.action.onEnd.vectors.stabilizer T := by
    have hU : (⨆ i, u.lift i) = u.U := u.w.together
    rw [← hU]
    refine iSup_le (fun j g hg => (N.action.conjugate_fixed _ _).mpr ?_)
    by_cases hj : j = i
    · subst j
      exact hc _ (N.action.layer_mem hg)
    · exact N.action.layers_commute he (u.lift j) (u.lift i) (u.lifts_commute j i hj)
        ⟨_,N.action.layer_mem hg⟩ ⟨T,ha⟩
  have hm := N.action.layer_le (show u.lift i ≤ u.U from u.w.upper_le i) ha
  have hcenter : N.action.layerCenter u.U = N.action.intertwiners ⊤ := u.center
  rw [← hcenter]
  refine (N.action.layer_center_iff _ _).mpr ⟨hm,N.action.centralizes_layer _ _ ?_ ?_⟩
  · exact fun z hz => (((N.action.layer_center_iff _ _).mp
      (N.action.layer_center_contains u.U he hz)).2 T hm).symm
  · exact fun g hg => (N.action.conjugate_fixed _ _).mp (hl hg)

include he in
theorem lift_simple [Nontrivial N.V] (hs : N.action.Simple) (i : u.Index) :
    IsSimpleRing (N.action.layerAlgebra (u.lift i)) := by
  have := N.action.factor_semisimple he hs u.U (u.lift i) (u.w.upper_le i) (u.w.normalized i)
  exact N.action.layer_simple he _ (u.lift_center he i)

end PerfectLayer
end GI.Vector.Affine.Frame
