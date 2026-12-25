module

public import GITheory.Auxiliary.SingleExponential.Central.Atlas
public import GITheory.Auxiliary.SingleExponential.Operators.Row

@[expose] public section

/-!
# A common permutation domain for the labels

The group acts trivially on the cut. Within a fixed cut, the row tests
separate all pairs by using the representative of the unit coset as
origin. The tests are shared across every orbit of the original input.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Equiv Coloring Representation.Label

variable {G X I : Type} [Group G] [Fintype X] [DecidableEq X] {π : G →* Perm X}

abbrev Marks (X : Type) [Fintype X] [DecidableEq X] :=
  X ⊕ (Domain X × Domain X)

def marks (π : G →* Perm X) : RightAction G (Marks X) where
  act l g := l.map id (Prod.map id (move X (π g⁻¹)))
  act_one := by rintro (_|⟨_,_⟩) <;> simp
  act_mul := by rintro (_|⟨_,_⟩) g k <;> simp

structure Marking (π : G →* Perm X) (I : Type) where
  faithful : Function.Injective π
  ρ : RightAction G I
  origin : I
  K : Subgroup (Perm X)
  T : Cut.Atlas K
  c : I → G → K
  one : ∀ i, c i 1 = 1
  mul : ∀ i g k, c i (g*k) = c i g * c (ρ.act i g) k
  onto : ∀ i a, ∃ g, ρ.act origin g = i ∧ c origin g = a

namespace Marking

variable (R : Marking π I)

abbrev Z := I × R.T.J

def pairs : RightAction G R.Z where
  act z g := (R.ρ.act z.1 g,R.T.shift.act z.2 (R.c z.1 g))
  act_one := by intro z; simp [R.one]
  act_mul := by intro z g k; simp [R.mul,RightAction.act_mul]

abbrev start (i : I) : R.Z := (i,R.T.start)

@[simp] theorem pairs_start (i : I) (g : G) :
    R.pairs.act (R.start i) g = R.start (R.ρ.act i g) := by
  simp [pairs,start]

theorem pairs_part (z : R.Z) (g : G) :
    R.T.part (R.pairs.act z g).2 = R.T.part z.2 :=
  R.T.part_shift _ _

def basePair (z : R.Z) : R.Z :=
  (R.origin,R.T.point (R.T.part z.2) (R.T.reachable z.2) 1)

theorem base_eq (z y : R.Z) (h : R.T.part z.2 = R.T.part y.2) :
    R.basePair z = R.basePair y := by
  unfold basePair
  simp only [h]

theorem covers (z : R.Z) : ∃ g, R.pairs.toPerm g (R.basePair z) = z := by
  let i := (R.basePair z).2
  obtain ⟨g,hg,hc⟩ := R.onto z.1 ((R.T.r i)⁻¹ * R.T.r z.2)
  refine ⟨g⁻¹,?_⟩
  rw [RightAction.toPerm_apply,inv_inv]
  apply Prod.ext hg
  change R.T.shift.act i (R.c R.origin g) = _
  rw [hc,Cut.Atlas.shift]
  simp only [mul_inv_cancel_left]
  apply R.T.point_iff.mpr
  exact ⟨(R.T.region _ (R.T.reachable z.2) 1).symm,by rw [mul_inv_cancel]; exact Subgroup.one_mem _⟩

def flag (l : Marks X) (z : R.Z) : Prop := match l with
  | .inl x => x ∈ R.T.part z.2
  | .inr (u,v) => rowFrom R.pairs.toPerm π (R.basePair z) z u v

theorem flag_act (g : G) (l : Marks X) (z : R.Z) :
    R.flag ((marks π).act l g) (R.pairs.act z g) ↔ R.flag l z := by
  rcases l with x|⟨u,v⟩
  · change x ∈ R.T.part (R.pairs.act z g).2 ↔ x ∈ R.T.part z.2
    rw [R.pairs_part]
  change rowFrom R.pairs.toPerm π (R.basePair (R.pairs.act z g)) _ u (move X (π g⁻¹) v) ↔
    rowFrom R.pairs.toPerm π (R.basePair z) z u v
  rw [R.base_eq _ _ (R.pairs_part z g)]
  simpa only [RightAction.toPerm_apply,inv_inv] using
    rowFrom_act R.pairs.toPerm π (R.basePair z) z u v g⁻¹

theorem separates (z y : R.Z) (h : ∀ l, R.flag l z ↔ R.flag l y) : z = y := by
  have e : R.T.part z.2 = R.T.part y.2 := Finset.ext fun x => h (.inl x)
  apply distinguishFrom R.pairs.toPerm π R.faithful (R.covers z)
  intro u v hu
  rw [R.base_eq _ _ e]
  exact (h (.inr (u,v))).mp hu

open scoped Classical in
def color (F : Type) [Field F] (l : Marks X) (z : R.Z) : F :=
  if R.flag l z then 1 else 0

theorem unique (F : Type) [Field F] (g : G) (z y : R.Z) :
    (∀ l, R.color F l z = R.color F ((marks π).act l g) y) ↔ R.pairs.act z g = y := by
  have eq (l : Marks X) (a b : R.Z) : R.color F l a = R.color F l b ↔
      (R.flag l a ↔ R.flag l b) := by
    by_cases ha : R.flag l a <;> by_cases hb : R.flag l b <;> simp [color,ha,hb]
  have he (l : Marks X) : R.color F l z =
      R.color F ((marks π).act l g) (R.pairs.act z g) := by
    classical
    exact if_congr (R.flag_act g l z).symm rfl rfl
  constructor
  · intro h
    apply R.separates
    intro l
    obtain ⟨a,rfl⟩ := ((marks π).actEquiv g).surjective l
    exact (eq _ _ _).mp ((he a).symm.trans (h a))
  rintro rfl
  exact he

end Marking
end GI.Auxiliary.SingleExponential.Central
