module

public import GITheory.Bound.Intersection.WreathGenerators
public import GITheory.Bound.Intersection.Paired
public import GITheory.Bound.Intersection.Inputs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public section

/-!
# I4. The two factors of a short request over trivial top

The first base is represented by a permutation cover with a supplied cyclic
normal subgroup in the quotient. The other base has a faithful action. Full
preimages are required in the common cover. The first projection still
contains its complete denominator.
-/

namespace GI.Faithful

/-- A current top from I2 together with the lifts of generators for the
cyclic normal subgroup required by I3. The trivial subgroup is permitted. -/
structure TopBase (d : ℕ) where
  degree : ℕ
  cover : Cover (Fin degree)
  classBound : GammaHat d cover.denote
  cyclicLifts : List cover.group
  normal : (listGroup (cyclicLifts.map cover.project)).Normal
  cyclic : IsCyclic (listGroup (cyclicLifts.map cover.project))

namespace TopBase

variable {d : ℕ} (J : TopBase d)

def subgroup : Subgroup J.cover.denote := listGroup (J.cyclicLifts.map J.cover.project)

instance : J.subgroup.Normal := J.normal

instance : IsCyclic J.subgroup := J.cyclic

noncomputable def logIndex : ℕ := Nat.clog 2 (Nat.card (J.cover.denote ⧸ J.subgroup))

end TopBase

/-- The faithful base is the product of the local and auxiliary groups
after choosing the small representations in G3. -/
structure LocalBase (d : ℕ) where
  degree : ℕ
  group : Subgroup (Equiv.Perm (Fin degree))
  classBound : GammaHat d group
  gens : List group
  generated : listGroup gens = ⊤

/-- The I3 solver sees just the first projected question. Its two cosets
are full preimages in the wreath cover. -/
structure TopQuestion (d : ℕ) where
  J : TopBase d
  q : ℕ
  positive : 1 ≤ q
  short : q ≤ d
  left : GeneratorCoset (Wreath J.cover.group (Fin q))
  right : GeneratorCoset (Wreath J.cover.group (Fin q))
  left_full : (Wreath.map (Fin q) J.cover.project).ker ≤ listGroup left.generators
  right_full : (Wreath.map (Fin q) J.cover.project).ker ≤ listGroup right.generators

namespace TopQuestion

variable {d : ℕ} (t : TopQuestion d)

abbrev Reply := Option (GeneratorCoset (Wreath t.J.cover.group (Fin t.q)))

def Exact (r : t.Reply) : Prop :=
  (GeneratorCoset.interpret r).solutions = t.left.solutions ∩ t.right.solutions

theorem classBound : GammaHat d (Wreath t.J.cover.denote (Fin t.q)) :=
  Wreath.gammaHat t.J.classBound (by simpa using t.short)

end TopQuestion

/-- The full request after taking preimages in the product wreath. -/
structure Short (d : ℕ) where
  J : TopBase d
  B : LocalBase d
  q : ℕ
  positive : 1 ≤ q
  short : q ≤ d
  left : GeneratorCoset (Wreath (J.cover.group × B.group) (Fin q))
  right : GeneratorCoset (Wreath (J.cover.group × B.group) (Fin q))
  left_full : (Wreath.map (Fin q) (J.cover.project.prodMap (MonoidHom.id B.group))).ker ≤
    listGroup left.generators
  right_full : (Wreath.map (Fin q) (J.cover.project.prodMap (MonoidHom.id B.group))).ker ≤
    listGroup right.generators

namespace Short

variable {d : ℕ} (r : Short d)

abbrev Source := Wreath (r.J.cover.group × r.B.group) (Fin r.q)
abbrev Top := Wreath r.J.cover.group (Fin r.q)
abbrev Local := Wreath r.B.group (Fin r.q)
abbrev Reply := Option (GeneratorCoset r.Source)

def Exact (ans : r.Reply) : Prop :=
  (GeneratorCoset.interpret ans).solutions = r.left.solutions ∩ r.right.solutions

def first : r.Source →* r.Top := Wreath.map _ (MonoidHom.fst _ _)
def second : r.Source →* r.Local := Wreath.map _ (MonoidHom.snd _ _)

theorem joint_injective : Function.Injective (r.first.prod r.second) :=
  Wreath.projections_injective

theorem classBound : GammaHat d (Wreath (r.J.cover.denote × r.B.group) (Fin r.q)) :=
  Wreath.gammaHat (Wreath.product_class r.J.classBound r.B.classBound) (by simpa using r.short)

theorem top_full {A : Subgroup r.Source}
    (h : (Wreath.map (Fin r.q) (r.J.cover.project.prodMap (MonoidHom.id r.B.group))).ker ≤ A) :
    (Wreath.map (Fin r.q) r.J.cover.project).ker ≤ A.map r.first := by
  intro x hx
  obtain ⟨hbase, houter⟩ := (Wreath.map_kernel _ _).mp hx
  let y : r.Source := ⟨fun i => (x.base i, 1), x.outer⟩
  refine ⟨y, h ((Wreath.map_kernel _ _).mpr ⟨?_, houter⟩), rfl⟩
  intro i
  exact Prod.ext (show r.J.cover.project (x.base i) = 1 from hbase i) rfl

def topQuestion : TopQuestion d where
  J := r.J
  q := r.q
  positive := r.positive
  short := r.short
  left := r.left.project r.first
  right := r.right.project r.first
  left_full := by
    rw [GeneratorCoset.project, listGroup_map]
    exact r.top_full r.left_full
  right_full := by
    rw [GeneratorCoset.project, listGroup_map]
    exact r.top_full r.right_full

/-- The second request uses two copies of the local domain with the block
points. It does not include the first projection's cover. -/
def squareDegree : ℕ := (r.q + r.q * r.B.degree) + (r.q + r.q * r.B.degree)

theorem squareDegree_eq : r.squareDegree = 2 * r.q * (r.B.degree + 1) := by
  rw [squareDegree, Nat.mul_succ, Nat.mul_assoc 2, Nat.two_mul, Nat.two_mul]
  omega

def localGens : List r.Local := Wreath.generators r.q r.B.gens

theorem localGens_spec : listGroup r.localGens = ⊤ := Wreath.generators_spec _ r.B.generated

theorem local_class : GammaHat d r.Local :=
  Wreath.gammaHat r.B.classBound (by simpa using r.short)

end Short

end GI.Faithful
