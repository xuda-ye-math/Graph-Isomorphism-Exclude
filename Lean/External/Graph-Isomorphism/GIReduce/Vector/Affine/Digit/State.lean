module

public import GIReduce.Vector.Affine.Induced.Route
public import GIReduce.Algebra.Finite.Scalar.Carries

@[expose] public section

/-!
# The residual exact vector equation

The current subgroup preserves the source row annihilators. The
current target has the same row annihilators as the source. Restricting
the subgroup and shifting back by a member preserves both invariants.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Restriction

open GI.FiniteAlgebra.Transport

variable [DecidableEq P] {C : N.Restriction} {v : N.V}

def agree (C : N.Restriction) (x y : N.V) :=
  ∀ i, C.child.action.annihilator (C.row x i) = C.child.action.annihilator (C.row y i)

theorem agree_move {x y : N.V} (h : C.agree x y) (g : N.G) :
    C.agree (N.action.act g x) (N.action.act g y) := by
  intro j
  obtain ⟨i,rfl⟩ := (C.outer.actEquiv g).surjective j
  change C.child.action.annihilator (C.row _ (C.outer.act i g)) =
    C.child.action.annihilator (C.row _ (C.outer.act i g))
  rw [C.row_act,C.row_act,← C.child.action.move_annihilator,← C.child.action.move_annihilator,h i]

structure Problem (C : N.Restriction) (v : N.V) where
  gens : List N.G
  target : N.V
  stable : ∀ g ∈ listGroup gens, C.agree (N.action.act g v) v
  compatible : C.agree target v

namespace Problem

variable (T : C.Problem v)

abbrev S := listGroup T.gens

def solutions := {g : N.G | g ∈ T.S ∧ N.action.act g v = T.target}

def outer : RightAction T.S C.Row := C.outer.comap T.S.subtype

theorem stable_at (g : T.S) (i : C.Row) :
    C.child.action.annihilator (C.child.action.act (C.route i g.val) (C.row v i)) =
    C.child.action.annihilator (C.row v (T.outer.act i g)) := by
  rw [← C.row_act]
  exact T.stable g.val g.property _

theorem shift (r : T.S) : C.agree (N.action.act r.val⁻¹ T.target) v :=
  fun i => (agree_move T.compatible r.val⁻¹ i).trans
    (T.stable _ (T.S.inv_mem r.property) i)

structure Violation (T : C.Problem v) where
  g : T.S
  i : C.Row
  moved : C.child.action.act (C.route i g.val) (C.row v i) ≠ C.row v (T.outer.act i g)

theorem Violation.nonzero {T : C.Problem v} (z : T.Violation) :
    C.row v z.i ≠ 0 := by
  intro h
  have ht := T.stable_at z.g z.i
  rw [h,map_zero] at ht
  have he : (1 : C.child.action.operators) ∈ C.child.action.annihilator 0 :=
    (C.child.action.mem_annihilator _ _).mpr (map_zero _)
  apply z.moved
  rw [h,map_zero]
  exact ((C.child.action.mem_annihilator _ _).mp (ht.le he)).symm

inductive Inspection (T : C.Problem v)
  | fixed (h : ∀ g ∈ T.S, N.action.act g v = v)
  | moved (z : T.Violation)

def inspect (hs : N.action.Simple) : T.Inspection := by
  let _ := N.coords.decEq
  if h : ∀ g ∈ T.gens, N.action.act g v = v then
    have hle : T.S ≤ N.action.vectors.stabilizer v :=
      (Subgroup.closure_le _).mpr (fun g hg => h g hg)
    exact .fixed (fun _ hg => hle hg)
  else
    push Not at h
    let t := Service.pick T.gens (fun g => N.action.act g v ≠ v) h
    let g : T.S := ⟨_,Subgroup.subset_closure t.property.1⟩
    have hx := mt (C.compare hs v v g.val).mp t.property.2
    push Not at hx
    let _ := C.child.coords.decEq
    let i := Service.pick (List.finRange C.reps.length)
      (fun i => C.child.action.act (C.route i g.val) (C.row v i) ≠ C.row v (T.outer.act i g))
      (by obtain ⟨i,hi⟩ := hx; exact ⟨i,List.mem_finRange _,hi⟩)
    exact .moved ⟨g,i.val,i.property.2⟩

end Problem
end Restriction
end GI.Vector.Affine.Frame
