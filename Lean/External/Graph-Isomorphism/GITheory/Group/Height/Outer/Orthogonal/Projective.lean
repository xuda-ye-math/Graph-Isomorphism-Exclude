module

public import GITheory.Group.Height.Outer.Orthogonal.Center

@[expose] public section

/-!
# Projective axes and the opposition test

An axis is represented by the conjugate of its translation subgroup.
Opposition tests whether one subgroup acts freely at the other axis,
and is therefore invariant under any group automorphism.
-/

namespace GI.Height.OuterBudget.Quad

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z}

def AxisRoot (hr : Regular R) (q : Omega R →* T) (g : Omega R) : Subgroup T :=
  (translations hr q).map (MulAut.conj (q g)).toMonoidHom

def Opp (X Y : Subgroup T) : Prop :=
  ∀ t ∈ X, t ∈ Subgroup.normalizer (Y : Set T) → t = 1

theorem axisRoot_one (hr : Regular R) (q : Omega R →* T) :
    AxisRoot hr q 1 = translations hr q := by
  rw [AxisRoot,map_one,map_one]
  exact Subgroup.map_id _

theorem axisRoot_mul (hr : Regular R) (q : Omega R →* T) (g h : Omega R) :
    AxisRoot hr q (g*h) = (AxisRoot hr q h).map (MulAut.conj (q g)).toMonoidHom := by
  rw [AxisRoot,AxisRoot,Subgroup.map_map,map_mul,map_mul]
  rfl

theorem opp_map_iff (a : MulAut T) (X Y : Subgroup T) :
    Opp (X.map a.toMonoidHom) (Y.map a.toMonoidHom) ↔ Opp X Y := by
  constructor
  · intro h t ht hn
    apply a.injective
    rw [map_one]
    apply h _ (Subgroup.mem_map_of_mem a.toMonoidHom ht)
    rw [← Subgroup.map_equiv_normalizer_eq]
    exact Subgroup.mem_map_of_mem a.toMonoidHom hn
  rintro h _ ⟨t,ht,rfl⟩ hn
  rw [← Subgroup.map_equiv_normalizer_eq] at hn
  obtain ⟨s,hs,he⟩ := hn
  exact (congrArg a (h t ht (a.injective he ▸ hs))).trans (map_one a)

end GI.Height.OuterBudget.Quad
