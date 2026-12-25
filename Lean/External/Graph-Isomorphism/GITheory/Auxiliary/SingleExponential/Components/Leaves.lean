module

public import GITheory.Auxiliary.SingleExponential.Components.Homogeneous
public import GITheory.Auxiliary.SingleExponential.Components.Orbit
public import GITheory.Auxiliary.SingleExponential.Operators.Leaves

@[expose] public section

/-!
# Prescribed endpoint cosets on one orbit

Source and target comparisons are retained as physical witnesses. The
correction at either endpoint supplies its own cosets even when another
rectangle sharing that endpoint uses a different witness.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Endpoints

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W] {P R : Family F G W} {x y : W}

structure Witnesses (P R : Family F G W) (x y : W) where
  src : Address P R → G → Wˣ × Wˣ
  tgt : Address P R → Wˣ × Wˣ
  source : ∀ z g, Pass P R (cut P R z x) (cut P R ((motion P R).act z g) x) g
    (src z g).1 (src z g).2
  target : ∀ z, Pass P R (cut P R z x) (cut P R z y) 1 (tgt z).1 (tgt z).2

namespace Witnesses

variable (s : Witnesses P R x y) (o : Orbit P R)

theorem moves (i : o.Index) (g : G) :
    Pass P R (o.value x i) (o.value x (o.action.act i g)) g
      (s.src (o.addr i) g).1 (s.src (o.addr i) g).2 := by
  simpa only [o.carries,Orbit.value] using s.source (o.addr i) g

omit [DecidableEq W] in
theorem stays (z : Address P R) :
    Pass P R (cut P R z x) (cut P R z x) 1 (s.src z 1).1 (s.src z 1).2 := by
  simpa only [RightAction.act_one] using s.source z 1

include s in
theorem left_proper (i : o.Index) (h : left P R x (o.addr i) ≠ ⊤) (j : o.Index) :
    left P R x (o.addr j) ≠ ⊤ := by
  obtain ⟨g,rfl⟩ := o.trans i j
  exact mt (left_top_iff (o.carries i g) (s.moves o i g)).mp h

include s in
theorem right_proper (i : o.Index) (h : right P R x (o.addr i) ≠ ⊤) (j : o.Index) :
    right P R x (o.addr j) ≠ ⊤ := by
  obtain ⟨g,rfl⟩ := o.trans i j
  exact mt (right_top_iff (o.carries i g) (s.moves o i g)).mp h

def onFirst (h : ∀ i, left P R x (o.addr i) ≠ ⊤) :
    Leaves R.motion o.action (fun i => (o.addr i).1) where
  equivariance i g := (first (o.carries i g)).symm
  K i := left P R x (o.addr i)
  proper := h
  U i g := R.correction _ (s.moves o i g).left
  V i := R.correction _ (s.target (o.addr i)).left
  identity i := (ratio (Pass.one P R (cut P R (o.addr i) x)) (s.stays (o.addr i))).1
  product i g k := by
    rw [← R.correction_mul]
    have e := (s.moves o i g).mul (s.moves o (o.action.act i g) k)
    rw [← o.action.act_mul] at e
    exact (ratio e (s.moves o i (g*k))).1
  normal i g := normal_left (o.carries i g) (s.moves o i g)

def onSecond (h : ∀ i, right P R x (o.addr i) ≠ ⊤) :
    Leaves P.motion o.action (fun i => (o.addr i).2) where
  equivariance i g := (second (o.carries i g)).symm
  K i := right P R x (o.addr i)
  proper := h
  U i g := P.correction _ (s.moves o i g).right
  V i := P.correction _ (s.target (o.addr i)).right
  identity i := (ratio (Pass.one P R (cut P R (o.addr i) x)) (s.stays (o.addr i))).2
  product i g k := by
    rw [← P.correction_mul]
    have e := (s.moves o i g).mul (s.moves o (o.action.act i g) k)
    rw [← o.action.act_mul] at e
    exact (ratio e (s.moves o i (g*k))).2
  normal i g := normal_right (o.carries i g) (s.moves o i g)

end Witnesses

end GI.Auxiliary.SingleExponential.Components.Endpoints
