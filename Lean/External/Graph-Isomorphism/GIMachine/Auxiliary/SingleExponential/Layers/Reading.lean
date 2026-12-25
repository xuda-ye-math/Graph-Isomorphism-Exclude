module

public import GIReduce.Auxiliary.SingleExponential.Layers.Tower
public import GIMachine.Auxiliary.SingleExponential.Layers.Counter

@[expose] public section

/-!
# Changing the assertion carried by a residue test

Conversion from the residue map to the quotient by the first
radical power has no effect on either observable output.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Layers

open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.Residue GI.Auxiliary.Radical

variable {F M G H : Type*} [Field F] [Ring M] [Algebra F M] [Group G] [Group H]
    (E : Family F G M) (B : Family F H M) (u : Mˣ)
    {Z : Type*} {n : ℕ} (first : Trial Z (∀ x, E.congruent B (bar F) u x))
    (next : ∀ i, i < n → Covered E B u (i+1) →
      Trial Z (∀ x, E.congruent B (layer E B i).after u x))

theorem initial {j : ℕ} (e : j = 0) (hj : j < n+1) (h : Covered E B u j) :
    let v := (tower E B u first next).test j hj h
    flag first = flag v ∧ ∀ z, v = .stop z → first = .stop z := by
  subst j
  cases first with
  | stop z =>
    refine ⟨rfl,fun w hw => ?_⟩
    change Trial.stop (P := Covered E B u 1) z = Trial.stop w at hw
    exact congrArg Trial.stop (Trial.stop.inj hw)
  | pass p =>
    refine ⟨rfl,fun z hz => ?_⟩
    change Trial.pass ((residue E B u).mpr p) = Trial.stop z at hz
    cases hz

end GI.RAM.Auxiliary.SingleExponential.Layers
