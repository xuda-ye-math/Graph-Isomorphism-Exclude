module

public import GITheory.LogSquared.Models.Scan
public import GITheory.LogSquared.Classical.AbsoluteInner
public import GITheory.LogSquared.Classical.MatrixFourth

@[expose] public section

/-!
# Pulling the given action along the actual central quotient
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open _root_.CFSG.Open GI.Simple.ClassicalBridge
variable {E K X : Type} [Field E] [Field K] [Algebra E K]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} {Q : ProjectiveRight E J X}

def innerAction (hJ : GI.Simple.inner T ≤ J) : T →* J :=
  toInner (MonoidHom.id T) hJ

omit [FiniteDimensional E X] in
theorem inner_pull {G : Type} [Group G] {hJ : GI.Simple.inner T ≤ J}
    (hi : Absolute K Q (innerAction hJ)) {f : G →* T} (hf : Function.Surjective f) :
    Absolute K Q (toInner f hJ) :=
  hi.pull f hf

/-- The representation field is independent of the selected matrix field. -/
def HasLines (Q : ProjectiveRight E J X) : Prop :=
  ∃ s, FourthLines Q s

theorem prime_ne (p : ℕ) (h : (p : K) ≠ 0) : (p : E) ≠ 0 := by
  intro hp
  apply h
  simpa only [map_natCast,map_zero] using congrArg (algebraMap E K) hp

theorem full_spanning (E X : Type) [Field E] [AddCommGroup X] [Module E X]
    [FiniteDimensional E X] :
    ∃ s : List X, Spans E s ∧ s.length = finrank E X := by
  let b := Module.finBasis E X
  refine ⟨List.ofFn b,?_,List.length_ofFn⟩
  have he : {x | x ∈ List.ofFn b} = Set.range b := by ext; simp [List.mem_ofFn]
  rw [Spans,he]
  exact b.span_eq

end GI.LogSquared.Models

