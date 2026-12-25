module

public import GITheory.Auxiliary.SingleExponential.Operators.Chart
public import GITheory.Auxiliary.SingleExponential.Operators.Motion
public import GITheory.Auxiliary.SingleExponential.Operators.Solutions
public import GITheory.Auxiliary.SingleExponential.Components.Local

@[expose] public section

/-!
# Simultaneous comparisons in stabilizer coordinates

A compatible table on the original labels represents the translated
local answers. Every local label is attained over any prescribed
pair of indices, so a single unsuccessful local test rules out
fullness of the simultaneous one.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

variable {G H I : Type*} [Group G] [Group H] {ρ : RightAction G I}

variable {K C V : Type*} [Field K] [Ring C] [Algebra K C] [AddCommGroup V] [Module K V]
    {B : Coefficients K H C} {P : Anchor B V} (A : Chart ρ H) (Q : Question P)

namespace Chart

def transport : Components.Transport G (I × V) where
  labels x y := {g | ρ.act x.1 g = y.1 ∧ A.label x.1 g ∈ Q.solutions x.2 y.2}
  identity x := ⟨ρ.act_one _,by rw [A.one]; exact ⟨1,Q.one _⟩⟩
  mul {x y z g h} u v := by
    refine ⟨chain u.1 v.1,?_⟩
    rw [A.mul,u.1]
    exact Q.compose u.2 v.2
  inv {x y g} u := by
    refine ⟨(ρ.act_eq_iff ..).mp u.1,?_⟩
    rw [← u.1,A.inv]
    exact Q.inv u.2

variable (x y : I → V)

def table := (A.transport Q).table ρ (fun i => (i,x i)) (fun i => (i,y i))

theorem entry (i j : I) (g : G) :
    g ∈ A.table Q x y i j ↔ ρ.act i g = j ∧ A.label i g ∈ Q.solutions (x i) (y j) :=
  ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩

theorem compatible : Compatible ρ (A.table Q x y) := (A.transport Q).compatible _ _ _

abbrev joint := Matches ρ (A.table Q x y)

theorem joint_iff (g : G) : g ∈ A.joint Q x y ↔
    ∀ i, A.label i g ∈ Q.solutions (x i) (y (ρ.act i g)) :=
  ⟨fun h i => (h i).2.2,fun h i => ⟨rfl,rfl,h i⟩⟩

theorem keeps : A.joint P.exactTest x y ⊆ A.joint Q x y := by
  intro g hg
  exact (A.joint_iff ..).mpr fun i => Q.necessary _ _ ((A.joint_iff ..).mp hg i)

theorem full : A.joint Q x y = Set.univ ↔ ∀ i j, Q.solutions (x i) (y j) = Set.univ := by
  constructor
  · intro e i j
    refine Set.eq_univ_of_forall fun a => ?_
    obtain ⟨g,hg,rfl⟩ := A.onto i j a
    exact ((A.entry Q x y i j g).mp ((A.transport Q).full_entry ρ _ _ e hg)).2
  intro h
  exact Set.eq_univ_of_forall fun g => (A.joint_iff ..).mpr fun i =>
    (h i _).symm ▸ Set.mem_univ _

theorem generated (l : List G) (top : listGroup l = ⊤) :
    A.joint Q x y = Set.univ ↔
      (∀ i, 1 ∈ Q.solutions (x i) (y i)) ∧
      ∀ g ∈ l, ∀ i, A.label i g ∈ Q.solutions (x i) (x (ρ.act i g)) := by
  have h := (A.transport Q).full_iff ρ (fun i => (i,x i)) (fun i => (i,y i)) l top
  refine h.trans ?_
  simp only [transport,Set.mem_ofPred_eq,ρ.act_one,A.one,true_and,eq_self]

theorem source (e : A.joint Q x y = Set.univ) (i j : I) (a : H) :
    a ∈ Q.solutions (x i) (x j) := by
  have all := (A.full Q x y).mp e
  have u : a ∈ Q.solutions (x i) (y j) := (all i j).symm ▸ Set.mem_univ _
  have v : 1 ∈ Q.solutions (x j) (y j) := (all j j).symm ▸ Set.mem_univ _
  simpa using Q.compose u (Q.inv v)

theorem proper (e : A.joint Q x y = Set.univ) {i : I} (h : Q.D (x i) ≠ ⊤) (j : I) :
    Q.D (x j) ≠ ⊤ := by
  obtain ⟨_,u⟩ := A.source Q x y e i j 1
  exact (Q.proper u).mp h

end Chart
end GI.Auxiliary.SingleExponential.Operators
