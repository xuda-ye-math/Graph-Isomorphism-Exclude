module

public import GIReduce.Bound.Height.Factors.Move

@[expose] public section

/-!
# Explicit transport of simple factors

Find the other factor number by generator tests. The isomorphisms
between the two permutation copies are evaluated in both directions
using the computed single-factor lifts. This recovers the maps for
an arbitrary lift of a coordinate, including the chosen representatives.
-/

namespace GI.Height.Compute.Enumeration

open Service Function

variable {G H G' H' X Y : Type} [Group G] [Group H] [Group G'] [Group H']
    {π : G →* H} {π' : G' →* H'} {n m : ℕ}
    (e : Enumeration π n) (f : Enumeration π' m) (a : Carry π π')

structure Transport where
  slots : e.Index ≃ f.Index
  value : ∀ i, e.target i ≃* f.target (slots i)
  exact : ∀ i x, value i (e.p i x) = f.p (slots i) (a.map x)

variable [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    [Fintype Y] [DecidableEq Y] [DecidableEq G']
    (E : Domain G' Y) (t : List G') (ht : listGroup t = ⊤)

def slots : e.Index ≃ f.Index where
  toFun i := (e.moved f a i D s hs).val
  invFun j := (f.moved e a.symm j E t ht).val
  left_inv i := Relates.unique _ _ _ _ (f.moved e a.symm _ E t ht).property
    (Relates.symm _ _ _ _ _ (e.moved f a i D s hs).property)
  right_inv j := Relates.unique _ _ _ _ (e.moved f a _ D s hs).property
    (Relates.symm _ _ _ _ _ (f.moved e a.symm j E t ht).property)

def carryValue (i : e.Index) (j : f.Index) (u : e.target i) :=
  f.p j (a.map (e.lift D s i u))

omit [DecidableEq G'] in
include hs in
theorem carryValue_apply (i : e.Index) (j : f.Index) (h : e.Relates f a i j) (x : G) :
    e.carryValue f a D s i j (e.p i x) = f.p j (a.map x) := by
  let z := e.lift D s i (e.p i x)
  have hz : e.p i (z*x⁻¹) = 1 := by
    rw [map_mul,map_inv,show e.p i z = e.p i x from e.lift_here D s hs _ _,mul_inv_cancel]
  have he := (h _).mp hz
  rw [map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one] at he
  exact he

def identify (i : e.Index) (j : f.Index) (h : e.Relates f a i j) :
    e.target i ≃* f.target j where
  toFun := e.carryValue f a D s i j
  invFun := f.carryValue e a.symm E t j i
  left_inv x := by
    obtain ⟨g,rfl⟩ := e.onto i x
    rw [e.carryValue_apply f a D s hs _ _ h,
      f.carryValue_apply e a.symm E t ht _ _ (Relates.symm _ _ _ _ _ h)]
    exact congrArg (e.p i) (a.map.symm_apply_apply _)
  right_inv x := by
    obtain ⟨g,rfl⟩ := f.onto j x
    rw [f.carryValue_apply e a.symm E t ht _ _ (Relates.symm _ _ _ _ _ h),
      e.carryValue_apply f a D s hs _ _ h]
    exact congrArg (f.p j) (a.map.apply_symm_apply _)
  map_mul' x y := by
    obtain ⟨g,rfl⟩ := e.onto i x
    obtain ⟨k,rfl⟩ := e.onto i y
    rw [← map_mul,e.carryValue_apply f a D s hs _ _ h,
      e.carryValue_apply f a D s hs _ _ h,e.carryValue_apply f a D s hs _ _ h,
      map_mul,map_mul]

def transport : e.Transport f a where
  slots := e.slots f a D s hs E t ht
  value i := e.identify f a D s hs E t ht i _ (e.moved f a i D s hs).property
  exact i := e.carryValue_apply f a D s hs i _ (e.moved f a i D s hs).property

end GI.Height.Compute.Enumeration

