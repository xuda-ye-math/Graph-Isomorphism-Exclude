module

public import GIReduce.Abelian.Types.Ordinary.Quartic.Profile

@[expose] public section

/-!
# A common transport for the comparison and the regular probe

A homogeneous job retains the actual permutation cover, a small
support for the local kernel and the reached path. The nonzero
case uses a single vector problem. When either vector is zero, the
answer is computed on this cover with no children and no requests.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tasks GI.Vector.Homogeneous GI.FiniteAlgebra.Transport

universe i

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

def vectorSize (t : Raised.Plan) (j : Internal d) :=
  ((OrbitSolver.domain t).eval (Scales.mk d).P j.measure)^39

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

def zeroPair (N : GI.Vector.Affine.Frame.{0,0} p P d) (x y : N.V) : N.Clipped :=
  (N.onePair x y).run (fun _ => none)

theorem zero_exact (x y : N.V) (h : x = 0 ∨ y = 0) :
    answers (zeroPair N x y).data = {g | N.action.act g x = y} := by
  apply N.onePair_exact
  intro a ha
  rcases h with rfl | rfl
  · simp [GI.Vector.Affine.Frame.onePair,Query.requests] at ha
  · by_cases hx : x = 0 <;> simp [GI.Vector.Affine.Frame.onePair,hx,Query.requests] at ha

omit [DecidableEq P] in
theorem short {a : N.Raw}
    (h : ∀ z, a = some z → z.generators.length ≤ Nat.card P * Nat.card P) :
    Tables.Compact (Fintype.card P) a := by
  intro z hz
  simpa only [Nat.card_eq_fintype_card,pow_two] using h z hz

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

end GI.Faithful.Ordinary.Frame.Quartic
