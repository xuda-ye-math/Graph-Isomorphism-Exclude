module

public import GIReduce.Bound.Height.Factors.Frame
public import GITheory.Bound.Rows.Display

@[expose] public section

/-!
# All simple positions of a product witness

Each position is a slot and a numbered simple quotient within
that slot. Its map is defined on the whole witness preimage.
A lift supported on a single position is recovered by two
successive lifts, first within its slot and then across slots.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Height GI.Height.Compute Subgroup Function

variable {d : ℕ} {j : Internal d} (F : Frame j)

noncomputable def Total : Subgroup j.cover.group := F.witnessSlice.group

instance total_normal : F.Total.Normal := F.witnessSlice.normal

noncomputable def fromTotal : F.Total →* F.kernel := inclusion F.witnessSlice_le

noncomputable def localize (i : Fin F.m) : F.Total →* F.localWitness i :=
  F.fromTotal.codRestrict _ fun x => (F.filtration i).witness_group.ge
    ((F.witnessSlice_iff (F.fromTotal x)).mp x.property i)

def raiseSlot (i : Fin F.m) (x : F.localWitness i) : F.Total :=
  ⟨(F.lift i x.val).val,
    F.witnessSlice_eq.ge (mem_map_of_mem _ (F.lift_family _ i x.val
      ((F.filtration i).witness_group.le x.property)))⟩

theorem localize_raise (i : Fin F.m) (x : F.localWitness i) :
    F.factorProjection i (F.localize i (F.raiseSlot i x)) = F.factorProjection i x :=
  Subtype.ext (F.same i x.val)

theorem localize_other (i k : Fin F.m) (h : i ≠ k) (x : F.localWitness i) :
    F.factorProjection k (F.localize k (F.raiseSlot i x)) = 1 :=
  Subtype.ext (F.different i k h x.val)

abbrev Axis := Σ i : Fin F.m, (F.factors i).Index

abbrev Atom (x : F.Axis) := (F.factors x.1).target x.2

noncomputable def axisMap (x : F.Axis) : F.Total →* F.Atom x :=
  ((F.factors x.1).p x.2).comp (F.localize x.1)

theorem axis_raise (i : Fin F.m) (a : (F.factors i).Index) (x : F.localWitness i) :
    F.axisMap ⟨i,a⟩ (F.raiseSlot i x) = (F.factors i).p a x := by
  let y := F.localize i (F.raiseSlot i x)
  have he : y*x⁻¹ ∈ (F.factorProjection i).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
    exact F.localize_raise i x
  have ht := MonoidHom.mem_ker.mp ((F.factors i).covers a he)
  rwa [map_mul,map_inv,mul_inv_eq_one] at ht

noncomputable def isolate (x : F.Axis) (u : F.Atom x) : F.Total :=
  F.raiseSlot x.1 ((F.factors x.1).lift (F.heightDomain.restrict _)
    (F.filtration x.1).roots x.2 u)

theorem isolate_here (x : F.Axis) (u : F.Atom x) : F.axisMap x (F.isolate x u) = u :=
  (F.axis_raise _ _ _).trans ((F.factors x.1).lift_here _ _ (F.filtration x.1).roots_eq _ _)

theorem isolate_away (x y : F.Axis) (hne : x ≠ y) (u : F.Atom x) :
    F.axisMap y (F.isolate x u) = 1 := by
  obtain ⟨i,a⟩ := x
  obtain ⟨k,b⟩ := y
  by_cases he : i = k
  · subst k
    rw [isolate,F.axis_raise]
    exact (F.factors i).lift_away _ _ (F.filtration i).roots_eq a u b
      (fun ha => hne (congrArg (Sigma.mk i) ha.symm))
  exact (F.factors k).covers b (F.localize_other i k he _)

theorem axis_onto (x : F.Axis) : Surjective (F.axisMap x) :=
  fun t => ⟨_,F.isolate_here x t⟩

theorem axis_injective : Injective fun x => (F.axisMap x).ker := by
  intro x y he
  by_contra hn
  obtain ⟨u,hu⟩ := exists_ne (1 : F.Atom x)
  have hm : F.isolate x u ∈ (F.axisMap x).ker := he.ge (F.isolate_away x y hn u)
  exact hu ((F.isolate_here x u).symm.trans (MonoidHom.mem_ker.mp hm))

end GI.Faithful.Ordinary.Frame
