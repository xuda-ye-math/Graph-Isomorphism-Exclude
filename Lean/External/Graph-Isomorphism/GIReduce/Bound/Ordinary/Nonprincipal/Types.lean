module

public import GIReduce.Bound.Ordinary.Nonprincipal.Gamma
public import GIReduce.Abelian.Types.Labels

@[expose] public section

/-!
# Locating a top-kernel type in an orbit sum

Every element of the upper section has the linear action of an element
of the top kernel. Hence the commutant of the top kernel preserves
both the orbit sum and its complementary fixed space. A primitive type
is therefore contained in the orbit sum as soon as its projection to
the orbit quotient is nonzero.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

open GI.Abelian.Types Solvable

variable (hu : w.U.map N.action.left.rangeRestrict ≤ (listGroup s).map N.action.left.rangeRestrict)

include hu

omit [DecidableEq P] [(listGroup s).Normal] in
theorem upper_action (g : N.G) (hg : g ∈ w.U) :
    ∃ k ∈ listGroup s, N.action.act k = N.action.act g := by
  obtain ⟨k,hk,he⟩ := hu (mem_map_of_mem N.action.left.rangeRestrict (w.U.inv_mem hg))
  have ht : N.action.left k = N.action.left g⁻¹ := congrArg Subtype.val he
  refine ⟨k⁻¹,(listGroup s).inv_mem hk,LinearMap.ext fun v => ?_⟩
  have hv := LinearEquiv.congr_fun ht v
  rwa [LinearRight.left_apply,LinearRight.left_apply,inv_inv] at hv

omit [DecidableEq P] [(listGroup s).Normal] in
theorem upper_stable {X : Submodule (ZMod p) N.V} (hx : StableOn N.action (listGroup s) X) :
    StableOn N.action w.U X := by
  intro g hg v hv
  obtain ⟨k,hk,he⟩ := w.upper_action s hu g hg
  rw [← he]
  exact hx _ hk _ hv

omit [DecidableEq P] [(listGroup s).Normal] in
theorem upper_fixed_fully (J : Subgroup N.G) (hj : J ≤ w.U) :
    Fully N.action (listGroup s) (fixed N.action J) := by
  intro A v hv g hg
  obtain ⟨k,hk,he⟩ := w.upper_action s hu g (hj hg)
  rw [← he,← respects_of_mem (U := ⊤) A.property k hk v Submodule.mem_top,he,hv _ hg]

theorem orbit_piece_fully :
    Fully N.action (listGroup s) ((w.orbitSystem s).piece O) :=
  w.upper_fixed_fully s hu _ (le_sup_right.trans ((w.orbitSystem s).full O).le)

theorem orbit_window_fully :
    Fully N.action (listGroup s) ((w.orbitSystem s).window O) :=
  w.upper_fixed_fully s hu _ ((w.orbitSystem s).inside O)

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

include hs hn

theorem orbit_type_inside (a : Frame.Types.Labels N s)
    (ha : ¬ part a ≤ (w.orbitSystem s).window O) :
    part a ≤ (w.orbitSystem s).piece O := by
  let Y := (w.orbitSystem s).piece O
  have hy := (w.orbit_stable s O).mono (w.orbit_in_stab s O)
  have hf : Fully N.action (listGroup s) (part a ⊓ Y) :=
    fun A v hv => ⟨part_fully a A v hv.1,w.orbit_piece_fully s O hu A v hv.2⟩
  have hz : part a ⊓ Y ≠ ⊥ := by
    intro hz
    apply ha
    intro v hv
    obtain ⟨u,hu',t,ht,rfl⟩ := Submodule.mem_sup.mp
      (((w.orbitSystem s).window_sup hs x.cocycle (noFixed hs w.active) hn O).ge
        (show v ∈ ⊤ from Submodule.mem_top))
    have he := (Submodule.eq_bot_iff _).mp hz (a.val.val u)
      ⟨⟨u,rfl⟩,w.orbit_piece_fully s O hu a.val _ hu'⟩
    have hi := part_fixed a hv
    rw [map_add,he,zero_add] at hi
    exact hi ▸ w.orbit_window_fully s O hu a.val _ ht
  have he := part_minimal (semisimple_normal hs _) a ((part_stable a).inf hy) hf inf_le_left hz
  exact he.ge.trans inf_le_right

theorem orbit_type_kernel (a : Frame.Types.Labels N s)
    (ha : part a ≤ (w.orbitSystem s).piece O) :
    (w.orbitGamma s O).ker = (component a).left.ker := by
  ext g
  rw [component,restrict_kernel]
  refine ⟨fun hg v hv => (w.orbitGamma_kernel s O hs hn g).mp hg v (ha hv),fun hg => ?_⟩
  exact w.orbit_factors s O hs hn (w.orbit_central_of_fixed s O hs (part_stable a)
    (part_nonzero a) ha (w.upper_stable s hu (part_stable a)) (w.orbit_inclusion s O g) hg)

theorem orbit_simple_kernel (a : Frame.Types.Labels N s)
    (ha : part a ≤ (w.orbitSystem s).piece O) :
    (w.orbitGamma s O).ker = (model a).left.ker :=
  (w.orbit_type_kernel s O hu hs hn a ha).trans (GI.Abelian.Types.kernel_eq
    (semisimple_normal hs _) a)

theorem orbit_constituent {X : Submodule (ZMod p) N.V}
    (hX : Constituent N.action (listGroup s) X) (hle : X ≤ (w.orbitSystem s).piece O) :
    (w.orbitGamma s O).ker = (restrict hX.stable).left.ker := by
  ext g
  rw [restrict_kernel]
  refine ⟨fun hg v hv => (w.orbitGamma_kernel s O hs hn g).mp hg v (hle hv),fun hg => ?_⟩
  exact w.orbit_factors s O hs hn (w.orbit_central_of_fixed s O hs hX.stable hX.nonzero
    hle (w.upper_stable s hu hX.stable) (w.orbit_inclusion s O g) hg)

end GI.Vector.Affine.Job.Seed
