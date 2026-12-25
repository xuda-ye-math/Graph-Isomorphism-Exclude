module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Children
public import GIReduce.Abelian.Types.Ordinary.Quartic.Bounds
public import GIReduce.Vector.Homogeneous.Quartic.Enlarged.Entry

@[expose] public section

/-!
# The two vector entries of an active equation

Comparison uses the stabilizer on the actual supporting sites. The
other entry asks the same solver to fix the identity operator on the
regular module of the old kernel. Its top is trivial. Neither entry
requires a new ordinary step or a charge for an extra child.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {hd : 5 ≤ d} (X : Tariff.Auxiliary.{1})

/-- The final summand carries the preliminary attachments of a split. -/
abbrev extended (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ)
    (X : Tariff.Auxiliary.{1}) :=
  (Quartic.jobs R t e hd k).sum ((vectors R t e).sum X)

namespace Linear

attribute [local instance] Task.typeDecidable Task.typeFintype

variable (L : Linear R t hd k)

abbrev address (w : Question L.equation) (h : L.reached (e := e) w) :
    (Mixed.family R e (extended R t e hd k X)).Node :=
  .inr (.inl (.inl (L.child w h)))

abbrev respond (w : Question L.equation) (h : L.reached (e := e) w) :=
  Mixed.Respond R t e (extended R t e hd k X) (L.address X w h)

theorem atMass (w : Question L.equation) (h : L.reached (e := e) w) :
    (Mixed.family R e (extended R t e hd k X)).mass (L.address X w h) = w.state.mass :=
  congrArg (Nat.cast : ℕ → ℝ) w.mass.symm

variable (V : VectorService R t e (extended R t e hd k X))

def comparison (a : L.Label) (x y : L.Vector a)
    (h : L.reached (e := e) (.compare a x y)) (go : L.respond X (.compare a x y) h) :
    Branch.Action go (Quartic.work t j) (Quartic.calls t j) := by
  let w : Question L.equation := .compare a x y
  let A := L.task.comparisonInput L.frame L.equation.source.inside L.equation.live L.exact a
  have eq : A.profile = w.state :=
    L.task.comparison_profile L.frame L.equation.source.inside L.equation.live L.exact a
  exact Transport.solve (L.address X w h) go V _ A
    (L.task.comparison_bounds L.frame a L.scope.measure)
    (L.task.comparison_roots_bound L.frame L.equation.source.inside L.equation.live L.exact a
      L.scope.measure)
    (eq.symm ▸ h)
    ((congrArg Mixed.State.mass eq).le.trans
      ((L.task.compare_local L.frame L.equation.source.inside L.equation.live a).trans
        (Nat.mul_le_mul_left 2 L.scope.localOrder)))
    (congrArg Mixed.State.label eq.symm)
    ((L.atMass X w h).trans (congrArg (fun s : Mixed.State => (s.mass : ℝ)) eq.symm))
    x y (fun a => a) (fun _ hs hc => ⟨hs,hc⟩)

def probe (a : L.Label) (h : L.reached (e := e) (.probe a)) (go : L.respond X (.probe a) h) :
    Branch.Action go (Quartic.work t j) (Quartic.calls t j) := by
  let w : Question L.equation := .probe a
  let A := L.task.kernelInput L.frame L.equation.source.inside L.equation.live a
  have eq : A.profile = w.state :=
    L.task.kernel_profile L.frame L.equation.source.inside L.equation.live a
  let one := (1 : (GI.Abelian.Types.component a).operators)
  exact Transport.solve (L.address X w h) go V _ A
    (L.task.kernel_bounds L.frame a L.scope.measure)
    (L.task.kernel_roots_bound L.frame L.equation.source.inside L.equation.live a L.scope.measure)
    (eq.symm ▸ h)
    ((congrArg Mixed.State.mass eq).le.trans
      ((L.task.probe_local L.frame L.equation.source.inside L.equation.live a).trans
        (Nat.mul_le_mul_left 2 L.scope.localOrder)))
    (congrArg Mixed.State.label eq.symm)
    ((L.atMass X w h).trans (congrArg (fun s : Mixed.State => (s.mass : ℝ)) eq.symm))
    one one (fun a => a) (fun _ hs hc => ⟨hs,hc⟩)

end Linear

end GI.Faithful.Ordinary.Frame.Quartic
