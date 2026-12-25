module

public import Isomorphism.SingleExponential.Auxiliary.Layers.Labels
public import Isomorphism.SingleExponential.Auxiliary.Layers.Quotient
public import Isomorphism.SingleExponential.Auxiliary.Components.Frame

@[expose] public section

/-!
# The first component problem of a balanced record

Keep the original faithful letters. The regular module of the first
quotient is the entire ambient space. The two coefficient images act
by multiplication and the two vectors are one and the residue target.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite

variable {w : Site} (t : w.Prepared) (r : t.Ready)

abbrev residueGoal := t.equation.residueSet r (t.firstOnLabels r) (t.secondOnLabels r)

theorem residue_iff (x : t.Labels) :
    t.route.cut.relabel x ∈ t.residueGoal r ↔ t.equation.firstLevel r x :=
  t.equation.residueSet_iff r _ _ x _ (t.first_iff r x) (t.second_iff r x)

theorem residue_keeps : w.goal ⊆ t.residueGoal r := by
  intro g hg
  obtain ⟨x,rfl⟩ := t.route.cut.onto g
  have hx : x ∈ t.route.answer := by rw [t.labels]; exact hg
  exact (t.residue_iff r x).mpr (t.equation.residueRequired r x hx)

theorem residue_all : t.residueGoal r = Set.univ ↔ ∀ a, t.equation.firstLevel r a := by
  constructor
  · intro all x
    exact (t.residue_iff r x).mp (all.symm ▸ Set.mem_univ _)
  intro all
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨x,rfl⟩ := t.route.cut.onto g
  exact (t.residue_iff r x).mpr (all x)

namespace RegularModel

variable (k : HistoryRAM.Equation) (a : k.Ready)

def fullBasis : IndexedBasis k.F (⊤ : Submodule k.F (k.residueRing a)) :=
  ⟨_,(k.residueBasis a).2.map Submodule.topEquiv.symm⟩

abbrev ring : Ring (k.residueRing a) := inferInstance
abbrev alg : Algebra k.F (k.residueRing a) := inferInstance

def decideEq : DecidableEq (k.residueRing a) :=
  (k.residueBasis a).2.equivFun.injective.decidableEq

def comparison {K X : Type} [Group K] [Fintype X] [DecidableEq X]
    (D : GI.Tables.Subset.Domain X) (π : K →* Equiv.Perm X) (inj : Function.Injective π)
    (l : List K) (hl : listGroup l = ⊤)
    (E B : GI.Auxiliary.Residue.Family k.F K a.1)
    (he : IsSemisimpleRing (E.map (k.reduction a)).coeff)
    (hb : IsSemisimpleRing (B.map (k.reduction a)).coeff)
    (x : IndexedBasis k.F (E.map (k.reduction a)).coeff)
    (y : IndexedBasis k.F (B.map (k.reduction a)).coeff) :
    Components.Comparison k.p K X (k.residueRing a) where
  D := D
  π := π
  inj := inj
  gens := l
  top := hl
  P := E.map (k.reduction a)
  R := B.map (k.reduction a)
  first := he
  second := hb
  V := ⊤
  invariant := GI.Auxiliary.SingleExponential.Components.Invariant.total _ _
  x := ⟨1,Submodule.mem_top⟩
  y := ⟨k.reduction a (k.targetUnit a).val,Submodule.mem_top⟩
  ambient := k.residueBasis a
  vBasis := fullBasis k a
  aBasis := x
  bBasis := y

end RegularModel

def residueComparison := RegularModel.comparison t.equation r w.j.charged.D.letters
  (w.j.charged.π.comp w.x.K.subtype) (w.j.charged.D.inj.comp w.x.K.subtype_injective)
  w.x.localList w.x.local_top (t.firstOnLabels r) (t.secondOnLabels r)
  (t.equation.imageLeft r) (t.equation.imageRight r)
  (t.equation.leftImage r) (t.equation.rightImage r)

theorem residue_small : (t.equation.residueBasis r).1 < w.j.dimension :=
  (t.equation.residueBound r).trans_lt t.strict

def residuePart : Components.Part w where
  W := t.equation.residueRing r
  ring := RegularModel.ring t.equation r
  alg := RegularModel.alg t.equation r
  finite := t.equation.residueFinite r
  dec := RegularModel.decideEq t.equation r
  raw := t.residueComparison r
  hm := (t.residue_small r).le
  room := (t.residue_small r).le.trans (Nat.le_self_pow (by decide) _)
  keeps := t.residue_keeps r

theorem first_exact : (t.residuePart r).q.goal = t.residueGoal r := rfl

theorem first_small : (t.residuePart r).q.dimension < w.j.dimension := t.residue_small r

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
