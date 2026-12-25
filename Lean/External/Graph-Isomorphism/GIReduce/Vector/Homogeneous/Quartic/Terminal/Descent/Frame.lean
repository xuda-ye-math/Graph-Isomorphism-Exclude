module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Stage
public import GIReduce.Bound.Ordinary.Elementary.Residual

@[expose] public section

/-!
# Denominators through the two children of an invariant cut

All group membership tests take place on the initial faithful cover.
An upper reply must retain the invisible subgroup before its generators
can define a lower child. Every exact reply passes this test.
-/

namespace GI.Vector.Homogeneous.Terminal.Subframe

open GI.Vector.Affine GI.FiniteAlgebra.Transport

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N M : Frame.{0,0} p P d} {L : Type} [Group L] {μ : N.G →* L}
    (i : Subframe N μ M) (x : Job M)

def Silent : Prop := ∀ g ∈ (μ.comp i.into).ker, x.f g = 0

def upper (C : M.Cut) : Subframe N μ C.upper where
  into := i.into
  inj := i.inj
  reads := i.reads
  full := i.full
  fixed := by
    intro g hg
    exact (C.upper.action.left_eq_one g).mpr
      (M.action.factors_quotient C.U C.stable g
        ((M.action.left_eq_one g).mp (i.fixed hg)))

theorem upper_silent (hx : i.Silent x) (C : M.Cut) :
    (i.upper C).Silent (x.quotient C) := by
  intro g hg
  change C.U.mkQ (x.f g) = 0
  exact (congrArg C.U.mkQ (hx g hg)).trans (map_zero _)

def lower (C : M.Cut) (s : List M.G) (h : μ.ker ≤ (listGroup s).map i.into) :
    Subframe N μ (C.lower.restrict s) where
  into := i.into.comp (listGroup s).subtype
  inj := i.inj.comp (listGroup s).subtype_injective
  reads g := i.reads g.val
  full := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := h hg
    exact ⟨⟨a,ha⟩,rfl⟩
  fixed := by
    intro g hg
    exact ((C.lower.restrict s).action.left_eq_one g).mpr
      (M.action.factors_subaction C.U C.stable g.val
        ((M.action.left_eq_one g.val).mp (i.fixed hg)))

theorem lower_silent (hx : i.Silent x) (C : M.Cut) (b : GeneratorCoset M.G)
    (h : μ.ker ≤ (listGroup b.generators).map i.into)
    (hv : (x.quotient C).Valid b) :
    (i.lower C b.generators h).Silent (x.checkedResidual C b hv) := by
  intro g hg
  exact Subtype.ext (hx g.val hg)

theorem contains (hx : i.Silent x) (b : GeneratorCoset M.G)
    (hb : b.solutions = x.solutions) : μ.ker ≤ (listGroup b.generators).map i.into := by
  intro g hg
  obtain ⟨a,rfl⟩ := i.full hg
  have hr : x.f b.rep = x.target := hb.le (mem_rightSet_self _ _)
  have ha : a*b.rep ∈ b.solutions := by
    rw [hb]
    change x.f (a*b.rep) = x.target
    rw [x.cocycle,hx a hg,map_zero,zero_add,hr]
  exact ⟨a,(mul_mem_rightSet _ _ _).mp ha,rfl⟩

variable [DecidableEq P]

def permits (l : List N.G) (s : List M.G) : Bool :=
  l.all (N.domain.member (s.map i.into))

theorem permits_iff (l : List N.G) (hl : listGroup l = μ.ker) (s : List M.G) :
    i.permits l s ↔ μ.ker ≤ (listGroup s).map i.into := by
  rw [permits,List.all_eq_true,← hl,← listGroup_map]
  exact ⟨fun h => (Subgroup.closure_le _).mpr fun g hg => (N.domain.member_iff _ g).mp (h g hg),
    fun h g hg => (N.domain.member_iff _ g).mpr (h (Subgroup.subset_closure hg))⟩

end GI.Vector.Homogeneous.Terminal.Subframe
