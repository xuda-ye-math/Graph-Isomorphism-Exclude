module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Weight
public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Law

@[expose] public section

/-!
# A full rectangle gives an oriented arc

Use the supplied source witness and append the supplied identity
transfer at its destination when requested. Realizing arbitrary
starting corrections gives the exact product law for the arc.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

open GI.Auxiliary.Residue Components Endpoints Module

def dest {W : Type} (x y : W) (t : Bool) : W := if t then y else x

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x : W} {z : Address P R}
    (full : Full P R x) (nz : cut P R z x ≠ 0)
variable [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff]
variable {y : W} (w : Witnesses P R x y)

def witnesses (z : Address P R) (t : Bool) (g : G) : Wˣ × Wˣ :=
  if t then w.src z g * w.tgt ((motion P R).act z g) else w.src z g

omit [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff] in
theorem witnesses_pass (z : Address P R) (t : Bool) (g : G) :
    Pass P R (cut P R z x) (cut P R ((motion P R).act z g) (dest x y t)) g
      (witnesses w z t g).1 (witnesses w z t g).2 := by
  cases t
  · exact w.source z g
  have h := (w.source z g).mul (w.target ((motion P R).act z g))
  rw [mul_one] at h
  exact h

omit [IsSemisimpleRing P.coeff] [IsSemisimpleRing R.coeff] in
theorem arbitrary (P : Family F G W) (i : P.Center) (g : G) (a : (Corner i)ˣ) :
    ∃ p, ∃ h : P.allows g p, P.correction i h = a := by
  classical
  obtain ⟨p,h,e⟩ := P.corrections_surjective g
    (Function.update (fun j : P.Center => (1 : (Corner j)ˣ)) i a)
  exact ⟨p,h,(e i).trans (Function.update_self ..)⟩

def bridge : Arc F G (Corner z.1) (Corner z.2) :=
  ⟨edge full nz,fun t g => weight full nz (witnesses_pass w z t g)⟩

include nz full w

theorem bridge_iff (t : Bool) (g : G) {p r : Wˣ} (hp : P.allows g p) (hr : R.allows g r) :
    Pass P R (cut P R z x) (cut P R ((motion P R).act z g) (dest x y t)) g p r ↔
      (bridge full nz w).out t g (R.correction z.1 hr) = P.correction z.2 hp :=
  edge_pass full nz (witnesses_pass w z t g) hp hr

theorem realize (t : Bool) (g : G) (a : (Corner z.1)ˣ) :
    ∃ p r, ∃ e : Pass P R (cut P R z x) (cut P R ((motion P R).act z g) (dest x y t)) g p r,
      R.correction z.1 e.left = a ∧ P.correction z.2 e.right = (bridge full nz w).out t g a := by
  obtain ⟨r,hr,eq⟩ := arbitrary R z.1 g a
  obtain ⟨p,hp,ep⟩ := arbitrary P z.2 g ((bridge full nz w).out t g a)
  exact ⟨p,r,(bridge_iff full nz w t g hp hr).mpr (by rw [eq,ep]),eq,ep⟩

theorem bridge_one :
    (bridge full nz w).out false 1 (R.motion.unit z.1) = P.motion.unit z.2 := by
  apply (bridge_iff full nz w false 1 P.identity R.identity).mp
  rw [RightAction.act_one]
  exact ⟨P.identity,R.identity,by simp [dest]⟩

theorem bridge_law (g : G) (next : cut P R ((motion P R).act z g) x ≠ 0) :
    Law g (Step.fromMotion R.motion (show R.labels.act z.1 g = _ from rfl))
      (Step.fromMotion P.motion (show P.labels.act z.2 g = _ from rfl))
      (bridge full nz w) (bridge full next w) := by
  constructor
  · exact edge_natural full nz rfl next (w.source z g)
  intro t h a b
  obtain ⟨p,r,e,er,ep⟩ := realize full nz w false g a
  obtain ⟨v,u,f,fr,fp⟩ := realize full next w t h b
  have c : Pass P R (cut P R z x) (cut P R ((motion P R).act z (g*h)) (dest x y t))
      (g*h) (p*v) (r*u) := by
    rw [RightAction.act_mul]
    exact e.mul f
  have m := (bridge_iff full nz w t (g*h) c.right c.left).mp c
  rw [R.correction_mul (show R.labels.act z.1 g = _ from rfl) rfl e.left f.left,
    P.correction_mul (show P.labels.act z.2 g = _ from rfl) rfl e.right f.right] at m
  erw [er,ep,fr,fp] at m
  exact m

end GI.Auxiliary.SingleExponential.Operators.Paths
