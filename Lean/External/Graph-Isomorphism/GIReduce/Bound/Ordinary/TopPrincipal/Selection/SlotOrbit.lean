module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Transitions
public import GITheory.Group.Sift.Orbit

@[expose] public section

/-!
# Transporting slots inside a fixed coordinate

The actual coordinate stabilizer acts on the slots. Its orbits refine
the types used for the ambient wreath product. Choosing one slot per
orbit and transporting to it turns every transition into an element
of the stabilizer of a single slot in the original group.
-/

namespace GI.Vector.Coordinates

open Equiv

variable {H S : Type} [Group H] (π : H →* Perm S)

structure SlotOrbit where
  anchor : S → S
  stable : ∀ g x, anchor (π g x) = anchor x
  transport : S → H
  target : ∀ x, π (transport x) x = anchor x

namespace SlotOrbit

abbrev Fix (x : S) := (RightAction.ofPerm π).stabilizer x

theorem mem_fix (x : S) (g : H) : g ∈ Fix π x ↔ π g x = x := by
  change (π g)⁻¹ x = x ↔ _
  rw [Perm.inv_eq_iff_eq,eq_comm]

variable {π} (R : SlotOrbit π)

theorem anchor_idem (x : S) : R.anchor (R.anchor x) = R.anchor x :=
  (congrArg R.anchor (R.target x).symm).trans (R.stable _ _)

theorem anchor_iff (x y : S) :
    R.anchor x = R.anchor y ↔ ∃ g : H, π g x = y := by
  constructor
  · intro h
    refine ⟨(R.transport y)⁻¹ * R.transport x,?_⟩
    rw [map_mul,map_inv,Perm.mul_apply,R.target,h,← R.target y,Perm.inv_def,Equiv.symm_apply_apply]
  rintro ⟨g,rfl⟩
  exact (R.stable g x).symm

def loop (j : S) (g : H) (x : S) (hx : R.anchor x = j) : Fix π j :=
  ⟨R.transport (π g x) * g * (R.transport x)⁻¹,by
    rw [mem_fix,← hx,← R.target x,map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,
      Perm.inv_def,Equiv.symm_apply_apply,R.target,R.stable,R.target]⟩

theorem loop_val (j : S) (g : H) (x : S) (hx : R.anchor x = j) :
    (R.loop j g x hx).val = R.transport (π g x) * g * (R.transport x)⁻¹ := rfl

abbrev Rep := {j : S // R.anchor j = j}

def embed : R.Rep ↪ S := ⟨Subtype.val,Subtype.val_injective⟩

def kind (x : S) : R.Rep := ⟨R.anchor x,R.anchor_idem x⟩

theorem kind_target (x : S) : π (R.transport x) x = R.embed (R.kind x) := R.target x

theorem kind_stable (g : H) (x : S) : R.kind (π g x) = R.kind x :=
  Subtype.ext (R.stable g x)

theorem kind_embed (j : R.Rep) : R.kind (R.embed j) = j := Subtype.ext j.property

def transitions : Transitions H R.kind (fun j => ↥(Fix π (R.embed j))) where
  π := π
  preserves := R.kind_stable
  step j g x hx := R.loop (R.embed j) g x (congrArg R.embed hx)
  mul j g h x hx := by
    apply Subtype.ext
    change R.transport (π (g*h) x) * (g*h) * (R.transport x)⁻¹ =
      R.transport (π g (π h x)) * g * (R.transport (π h x))⁻¹ *
        (R.transport (π h x) * h * (R.transport x)⁻¹)
    rw [map_mul,Perm.mul_apply]
    group

theorem step_val (j : R.Rep) (g : H) (x : S) (hx : R.kind x = j) :
    (R.transitions.step j g x hx).val = R.transport (π g x) * g * (R.transport x)⁻¹ := rfl

def localTransitions {A : R.Rep → Type} [∀ j, Group (A j)]
    (q : ∀ j, Fix π (R.embed j) →* A j) : Transitions H R.kind A :=
  R.transitions.map q

section Scan

variable (π) [Fintype S] [DecidableEq S] (s : List H) (hs : listGroup s = ⊤)
    (xs : List S) (hxs : ∀ x, x ∈ xs)

def orbit (x : S) := Sift.reached (RightAction.ofPerm π) x s (Fintype.card S)

include hs in
theorem mem_orbit (x y : S) : y ∈ orbit π s x ↔ ∃ g, π g x = y := by
  rw [orbit,Sift.mem_reached]
  constructor
  · rintro ⟨g,_,rfl⟩
    exact ⟨g⁻¹,by rw [map_inv,RightAction.ofPerm_act]⟩
  rintro ⟨g,rfl⟩
  obtain ⟨u,hu,he⟩ := Sift.orbitReps_complete (RightAction.ofPerm π) x s
    (g := g⁻¹) (by rw [hs]; trivial)
  rw [RightAction.ofPerm_act π x g⁻¹,map_inv,inv_inv] at he
  exact ⟨u,hu,he⟩

include hs in
theorem orbit_stable (g : H) (x : S) : orbit π s (π g x) = orbit π s x := by
  ext y
  rw [mem_orbit π s hs,mem_orbit π s hs]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u*g,by rw [map_mul,Perm.mul_apply]⟩
  rintro ⟨u,rfl⟩
  exact ⟨u*g⁻¹,by rw [map_mul,map_inv,Perm.mul_apply,Perm.inv_def,Equiv.symm_apply_apply]⟩

def first (x : S) := (xs.find? fun y => decide (y ∈ orbit π s x)).getD x

include hxs in
theorem first_some (x : S) :
    (xs.find? fun y => decide (y ∈ orbit π s x)) = some (first π s xs x) := by
  unfold first
  cases h : xs.find? fun y => decide (y ∈ orbit π s x) with
  | some => rfl
  | none =>
    have he : x ∈ orbit π s x := (Sift.mem_reached _ _ _).mpr
      ⟨1,Sift.orbitReps_one _ _ _,RightAction.act_one _ _⟩
    exact (List.find?_eq_none.mp h x (hxs x) (decide_eq_true he)).elim

def route (x : S) : H :=
  (((Sift.orbitReps (RightAction.ofPerm π) x s).find? fun g =>
    decide ((RightAction.ofPerm π).act x g = first π s xs x)).getD 1)⁻¹

include hxs in
theorem route_target (x : S) : π (route π s xs x) x = first π s xs x := by
  have hf := List.find?_some (first_some π s xs hxs x)
  have hm : first π s xs x ∈ orbit π s x := of_decide_eq_true hf
  obtain ⟨g,hg,he⟩ := (Sift.mem_reached _ _ _).mp hm
  unfold route
  cases h : (Sift.orbitReps (RightAction.ofPerm π) x s).find? fun u =>
      decide ((RightAction.ofPerm π).act x u = first π s xs x) with
  | none => exact (List.find?_eq_none.mp h g hg (decide_eq_true he)).elim
  | some u =>
    change π u⁻¹ x = _
    rw [map_inv]
    have he' := List.find?_some h
    exact of_decide_eq_true he'

def scan : SlotOrbit π where
  anchor := first π s xs
  stable g x := by
    have he := first_some π s xs hxs (π g x)
    simp only [orbit_stable π s hs,first_some π s xs hxs] at he
    exact Option.some.inj he.symm
  transport := route π s xs
  target := route_target π s xs hxs

end Scan
end SlotOrbit
end GI.Vector.Coordinates
