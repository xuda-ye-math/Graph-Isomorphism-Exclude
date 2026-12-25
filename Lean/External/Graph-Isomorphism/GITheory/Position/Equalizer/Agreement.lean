module

public import GITheory.Position.Batches.Positions
public import GITheory.Position.Tests
public import GITheory.Table.Branches
public import Mathlib.Tactic.Group

@[expose] public section

/-!
# Comparing two elements on a subset of positions

A partial equality means that the quotient fixes the specified slots
pointwise, including their local coordinates. Its intersection with a
coset of pairs is again a coset as soon as the first projected subgroup
preserves that subset. No condition is needed on the second projection.
-/

namespace GI.Position.Equalizer

open Batches WreathAction

universe u v
variable {G X : Type v} {S : Type u} [Group G] [Group S] (w : S →* Wreath G X)

abbrev positions := (subsets w).comap (MonoidHom.fst S S)

def agrees (I : Finset X) (z : S × S) : Prop := z.1*z.2⁻¹ ∈ (slots w).lock I

def constrained (I : Finset X) (p : GeneratorCoset (S × S)) : Set (S × S) :=
  {z | z ∈ p.solutions ∧ agrees w I z}

def ready (I : Finset X) (p : GeneratorCoset (S × S)) :=
  listGroup p.generators ≤ (positions w).stabilizer I

variable {I J : Finset X} {p q : GeneratorCoset (S × S)}

theorem diff_mem {x y : S × S} (hx : x ∈ p.solutions) (hy : y ∈ p.solutions) :
    x*y⁻¹ ∈ listGroup p.generators := by
  change x ∈ RightSet (listGroup p.generators) p.rep at hx
  rwa [rightSet_eq_of_mem (show y ∈ RightSet _ _ from hy),mem_rightSet] at hx

theorem ready_mono (hp : ready w I p) (h : q.solutions ⊆ p.solutions) : ready w I q := by
  intro g hg
  have hg' : g*q.rep ∈ q.solutions := (mul_mem_rightSet _ _ _).mpr hg
  have hu : q.rep ∈ q.solutions := mem_rightSet_self _ _
  have hd := diff_mem (h hg') (h hu)
  rw [mul_inv_cancel_right] at hd
  exact hp hd

theorem normalizes {a : S × S} (ha : (positions w).act I a = I)
    {b : S} (hb : b ∈ (slots w).lock I) : a.1*b*a.1⁻¹ ∈ (slots w).lock I := by
  apply (slots w).mem_lock.mpr
  intro x hx
  have hx' : (w a.1).outer⁻¹ x ∈ I := by
    rw [← ha]
    exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
  have h := (slots w).carry a.1 b _ ((slots w).mem_lock.mp hb _ hx')
  change a.1*b*a.1⁻¹ ∈ (slots w).idle ((w a.1).outer ((w a.1).outer⁻¹ x)) at h
  simpa only [Equiv.Perm.inv_def,Equiv.apply_symm_apply] using h

theorem closed (hp : ready w I p) : TernaryClosed (constrained w I p) := by
  rintro g h k ⟨hg,eg⟩ ⟨hh,eh⟩ ⟨hk,ek⟩
  refine ⟨rightSet_ternary _ _ hg hh hk,?_⟩
  let K := (slots w).lock I
  have hn := normalizes w (a := g*h⁻¹) (hp (diff_mem hg hh)) (K.mul_mem ek (K.inv_mem eh))
  have hx := K.mul_mem hn eg
  unfold agrees
  convert hx using 1
  simp only [Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv]
  group

theorem union [DecidableEq X] (x : S × S) :
    agrees w (I ∪ J) x ↔ agrees w I x ∧ agrees w J x := by
  rw [agrees,Slots.lock_union,Subgroup.mem_inf]
  rfl

end GI.Position.Equalizer
