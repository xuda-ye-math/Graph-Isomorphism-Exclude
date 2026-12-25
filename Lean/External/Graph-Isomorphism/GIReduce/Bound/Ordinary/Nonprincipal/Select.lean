module

public import GIReduce.Bound.Ordinary.Nonprincipal.Types
public import GIReduce.Bound.Ordinary.Nonprincipal.Coordinates

@[expose] public section

/-!
# Selecting a supporting type by quotient tests

Apply each computed central idempotent to the original spanning rows.
The first image not annihilated by the orbit quotient gives a suitable
type. No choice of a simple submodule is used in the computation.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

open GI.Abelian.Types Solvable

def orbitZero (a : Frame.Types.Labels N s) : Bool :=
  let _ := (w.orbitCoords s O).decEq
  (N.coords.gens.map a.val.val).all fun v =>
    decide (((w.orbitSystem s).window O).mkQ v = (0 : (w.orbitSystem s).Component O))

theorem orbitZero_iff (a : Frame.Types.Labels N s) :
    w.orbitZero s O a ↔ part a ≤ (w.orbitSystem s).window O := by
  have hr : rowSpan (ZMod p) (N.coords.gens.map a.val.val) = part a := by
    rw [rowSpan_map,N.coords.spans,Submodule.map_top]
  rw [← hr,rowSpan,Submodule.span_le]
  let _ := (w.orbitCoords s O).decEq
  rw [orbitZero,List.all_eq_true]
  constructor
  · exact fun h _ hv => (Submodule.Quotient.mk_eq_zero _).mp (of_decide_eq_true (h _ hv))
  · exact fun h _ hv => decide_eq_true ((Submodule.Quotient.mk_eq_zero _).mpr (h hv))

variable (hs : N.action.Simple) (hp : 0 < N.dimension)

def orbitCandidates : List (Frame.Types.Labels N s) :=
  (Frame.Types.roster N s hs hp).filter fun a => !w.orbitZero s O a

theorem orbitCandidates_iff (a : Frame.Types.Labels N s) :
    a ∈ w.orbitCandidates s O hs hp ↔ ¬ part a ≤ (w.orbitSystem s).window O := by
  rw [orbitCandidates,List.mem_filter,and_iff_right (Frame.Types.roster_full N s hs hp a),
    Bool.not_eq_true',← Bool.not_eq_true,w.orbitZero_iff]

theorem orbitCandidates_size : (w.orbitCandidates s O hs hp).length ≤ N.width ^ 2 :=
  (List.length_filter_le _ _).trans (Frame.Types.roster_size N s hs hp)

variable (hn : ¬ Principal N.action x.f)

include hn in
theorem orbitCandidates_nonempty : w.orbitCandidates s O hs hp ≠ [] := by
  intro he
  have ht : ⊤ ≤ (w.orbitSystem s).window O := by
    have := finite_commutant N.action (listGroup s)
    rw [← parts_span (N.action.intertwiners (listGroup s))]
    refine iSup_le fun a => of_not_not fun h => ?_
    have hm := (w.orbitCandidates_iff s O hs hp a).mpr h
    rw [he] at hm
    contradiction
  apply (w.orbitSystem s).nonzero hs x.cocycle (noFixed hs w.active) hn O
  exact (Submodule.eq_bot_iff _).mpr fun _ hv =>
    (w.orbitSystem s).joint (noFixed hs w.active) hv (ht Submodule.mem_top)

def orbitType : Frame.Types.Labels N s :=
  (w.orbitCandidates s O hs hp).head (w.orbitCandidates_nonempty s O hs hp hn)

variable (hu : w.U.map N.action.left.rangeRestrict ≤ (listGroup s).map N.action.left.rangeRestrict)

include hu

theorem orbitType_inside :
    part (w.orbitType s O hs hp hn) ≤ (w.orbitSystem s).piece O :=
  w.orbit_type_inside s O hu hs hn _ ((w.orbitCandidates_iff s O hs hp _).mp
    (List.head_mem (w.orbitCandidates_nonempty s O hs hp hn)))

theorem orbitType_degree :
    GI.Abelian.Types.degree (w.orbitType s O hs hp hn) ≤ Module.finrank (ZMod p) ((w.orbitSystem s).Component O) := by
  rw [w.orbit_dimension s O hs hn]
  exact (degree_le _).trans (Submodule.finrank_mono (w.orbitType_inside s O hs hp hn hu))

theorem orbitType_kernel :
    (w.orbitGamma s O).ker = (component (w.orbitType s O hs hp hn)).left.ker :=
  w.orbit_type_kernel s O hu hs hn _ (w.orbitType_inside s O hs hp hn hu)

theorem orbitType_equiv :
    Nonempty (w.OrbitImage s O ≃* GI.Abelian.Types.image (w.orbitType s O hs hp hn)) :=
  images_equiv _ _ (w.orbitType_kernel s O hs hp hn hu)

theorem orbitType_faithful :
    let a := w.orbitType s O hs hp hn
    ∃ ρ : w.OrbitImage s O →* (simple a ≃ₗ[ZMod p] simple a),
      Function.Injective ρ ∧ GI.Linear.Irreducible ρ ∧
      ∀ g, ρ ((w.orbitGamma s O).rangeRestrict g) = (model a).left g := by
  let a := w.orbitType s O hs hp hn
  let f := (w.orbitGamma s O).rangeRestrict
  have he : f.ker = (model a).left.ker :=
    (w.orbitGamma s O).ker_rangeRestrict.trans
      (w.orbit_simple_kernel s O hu hs hn a (w.orbitType_inside s O hs hp hn hu))
  have hf := (w.orbitGamma s O).rangeRestrict_surjective
  obtain ⟨ρ,hρ⟩ := GI.Simple.descend f hf (model a).left he.le
  refine ⟨ρ,?_,⟨(irreducible a).nontrivial,fun W hw => (irreducible a).invariant W ?_⟩,hρ⟩
  · apply ρ.ker_eq_bot_iff.mp
    apply bot_unique
    intro y hy
    obtain ⟨g,rfl⟩ := hf y
    have hg : g ∈ (model a).left.ker := (hρ g).symm.trans (MonoidHom.mem_ker.mp hy)
    exact MonoidHom.mem_ker.mp (he.ge hg)
  · rintro ⟨_,g,rfl⟩ v hv
    change (model a).left g v ∈ W
    rw [← hρ]
    exact hw _ _ hv

end GI.Vector.Affine.Job.Seed
