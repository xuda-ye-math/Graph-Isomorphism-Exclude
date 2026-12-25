module

public import GIReduce.Bound.Enumeration.Ordinary.Schedule
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Actions

@[expose] public section

/-!
# Homogeneous vectors at the existing mixed addresses

Only nonzero pairs call the recursive vector service. The address,
answer type and rank certificate are those of the original question.
The local allowance is evaluated at the enumeration scale.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tasks GI.Vector.Homogeneous GI.FiniteAlgebra.Transport

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

export GI.Faithful.Ordinary.Frame.Quartic (vectorSize Child vectors vectorPort extended)

/-- Both sorts of question enter with the same numerical bounds.
The final map changes only the type of the reply at the address. -/
abbrev VectorService (R : Frame j) (t : Raised.Plan) (e : ℕ) (X : Tariff.Auxiliary.{i}) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v),
    N.Bounds (vectorSize t j) → A.roots.length ≤ (vectorSize t j)^12 →
    Mixed.Reached R e A.profile → A.profile.mass ≤ 2 * R.maxLog →
    ∀ (z : (Mixed.family R e X).Node) (go : Mixed.Respond R t e X z),
      (Mixed.family R e X).label z = A.profile.label →
      (Mixed.family R e X).mass z = A.profile.mass →
      ∀ (y : N.VectorPair) (finish : N.Raw → (Mixed.family R e X).Reply z),
        (∀ a, y.Good a → (Mixed.family R e X).Good z (finish a)) →
        Branch.Action go (work t j) (calls t j)

namespace Transport

export GI.Faithful.Ordinary.Frame.Quartic.Transport (zeroPair zero_exact short)

variable (z : (Mixed.family R e X).Node) (go : Mixed.Respond R t e X z)

def done (a : (Mixed.family R e X).Reply z) (ha : (Mixed.family R e X).Good z a) :
    Branch.Action go (work t j) (calls t j) where
  body := .done a
  visits _ := []
  valid _ _ _ := ha
  localCost _ := Nat.zero_le _
  requests _ := Nat.zero_le _
  balanced _ := (Mixed.family R e X).terminal z

def solve (V : VectorService R t e X) (N : GI.Vector.Affine.Frame.{0,0} p P d)
    (A : Relative N u w v) (hn : N.Bounds (vectorSize t j))
    (hr : A.roots.length ≤ (vectorSize t j)^12) (path : Mixed.Reached R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (hl : (Mixed.family R e X).label z = A.profile.label)
    (hm : (Mixed.family R e X).mass z = A.profile.mass)
    (x y : N.V) (finish : N.Raw → (Mixed.family R e X).Reply z)
    (sound : ∀ a, answers a = A.denote ⁻¹' {g | A.linear.act g x = y} →
      Tables.Compact (Fintype.card P) a → (Mixed.family R e X).Good z (finish a)) :
    Branch.Action go (work t j) (calls t j) := by
  let _ := N.coords.decEq
  by_cases h : x = 0 ∨ y = 0
  · let c := zeroPair N x y
    exact done z go (finish c.data)
      (sound _ ((zero_exact x y h).trans (A.solution x y).symm) (short (N := N) c.short))
  · exact V N A hn hr path localMass z go hl hm
      ⟨x,y,fun hx => h (.inl hx),fun hy => h (.inr hy)⟩ finish
      (fun a ha => sound a (ha.1.trans (A.solution x y).symm) (short (N := N) ha.2))

end Transport

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {hd : 5 ≤ d} (X : Tariff.Auxiliary.{1})

abbrev Linear (R : Frame j) (t : Raised.Plan) (hd : 5 ≤ d) (k : ℕ) :=
  Quartic.Linear R t hd k

namespace Linear

attribute [local instance] Task.typeDecidable Task.typeFintype

variable (L : Linear R t hd k)

variable (V : VectorService R t e (extended R t e hd k X))

def comparison (a : L.Label) (x y : L.Vector a)
    (h : L.reached (e := e) (.compare a x y)) (go : L.respond X (.compare a x y) h) :
    Branch.Action go (Enumeration.work t j) (Enumeration.calls t j) := by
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
    Branch.Action go (Enumeration.work t j) (Enumeration.calls t j) := by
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

end GI.Faithful.Ordinary.Frame.Enumeration
