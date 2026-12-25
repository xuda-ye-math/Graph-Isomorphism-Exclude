module

public import GITheory.Auxiliary.SingleExponential.Linearization.CommonMatrix
public import GITheory.Auxiliary.SingleExponential.Linearization.Realized

@[expose] public section

/-!
# The matrix test is equivalent to the next congruence

One direction retains the matrix of the given physical pair. In
the other, the lift recovered from a successful matrix comparison
may still need a correction of residue one.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.Radical.Layer

open Module MulOpposite GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Linearization

variable {F M G : Type*} [Field F] [Ring M] [Algebra F M] [Group G]
    {L : Layer F M}

namespace Lifts

variable (S : L.Lifts G) (s : L.Section) (w : L.V)
variable [Finite M] (hw : L.linear w = L.delta) (t : L.Target)

open GI.Auxiliary.SingleExponential.Components
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

def initialMatrix := s.augmented.embed (1,-w)
def targetMatrix := s.augmented.embed (1,t.moved w)

theorem matrix_pass {a : G} {g : L.motions} (v : S.valid a g) (e : t.next g) :
    let D := S.over s w hw
    let m := (S.action s w hw).matrix ⟨(a,g),v⟩
    Pass D.family D.family (initialMatrix s w) (targetMatrix s w t) a m m := by
  let u : S.group := ⟨(a,g),v⟩
  have ok := (S.over s w hw).permits u
  have eq := (S.at_source s w hw u (t.moved w)).mpr (S.necessary w t a g hw v e)
  have hit := (S.action s w hw).transport u (1,-w)
  rw [eq] at hit
  exact ⟨ok,ok,hit⟩

theorem matrix_exact [Finite s.augmented.ambient] [IsSemisimpleRing L.base] (a : G) :
    let P := (S.over s w hw).family
    a ∈ solutions P P (initialMatrix s w) (targetMatrix s w t) ↔ S.exact t a := by
  intro P
  constructor
  · intro h
    obtain ⟨g,e,z⟩ := ((S.over s w hw).exact
      (x := (1,-w)) (y := (1,t.moved w)) rfl rfl a).mp h
    have v := (S.at_source s w hw g _).mp z
    change S.label g = a at e
    subst a
    exact (S.exact_iff w t _ hw).mpr ⟨_,S.group_valid g,v⟩
  · rintro ⟨g,v,e⟩
    exact ⟨_,_,S.matrix_pass s w hw t v e⟩

end Lifts

end GI.Auxiliary.Radical.Layer
