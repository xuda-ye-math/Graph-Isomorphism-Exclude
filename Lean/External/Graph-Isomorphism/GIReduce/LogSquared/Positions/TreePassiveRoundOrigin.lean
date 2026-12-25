module

public import GIReduce.LogSquared.Positions.TreePassiveRoundFaithful

@[expose] public section

/-!
# Instantiate the first panel from the named faithful factors
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra Module FrameTree Discrepancy
variable {p r C : ℕ}

def Local.bits {I : Type} {T : I → Type} [∀ i, Group (T i)] (L : Local T) (i : I) :=
  finrank (L.E i) (L.V i) * Nat.clog 2 (Nat.card (L.E i))

structure InitialFamily (p r C : ℕ) where
  I : Type
  [fin : Fintype I]
  [eq : DecidableEq I]
  T : I → Type
  [group : ∀ i, Group (T i)]
  [points : ∀ i, Fintype (T i)]
  [equal : ∀ i, DecidableEq (T i)]
  L : Local T
  [fields : ∀ i, Finite (L.E i)]
  prime : ∀ i, CharP (L.E i) p
  faithful : ∀ i, Function.Injective (Test.matrix (L.act i))
  positive : 0 < r
  count : Fintype.card I + 1 ≤ 2^r
  width : ∀ i, L.bits i ≤ r
  order : ∀ i, Nat.clog 2 (Nat.card (T i)) ≤ C*(eighth r)^7*L.bits i
  small : ∀ i, Small ((eighth r)^14) (T i)

attribute [instance] InitialFamily.fin InitialFamily.eq InitialFamily.group InitialFamily.points
  InitialFamily.equal InitialFamily.fields

variable (A : InitialFamily p r C)

def InitialFamily.widthSum := ∑ i, A.L.bits i
def InitialFamily.mass := ∑ i, Nat.clog 2 (Nat.card (A.T i))
def InitialFamily.limits := limitsAt r (eighth r) (C*(eighth r)^7*r) A.mass

abbrev finiteVectors (F V : Type) [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] [Finite F] : Fintype V :=
  let _ := Fintype.ofFinite F
  Fintype.ofEquiv _ (Module.finBasis F V).equivFun.symm.toEquiv

def InitialFamily.panel : Panel A.limits where
  I := A.I
  T := A.T
  L := A.L
  fields := A.fields
  vectors i := finiteVectors (A.L.E i) (A.L.V i)
  vecEq i := Classical.typeDecidableEq _
  forms i := finiteVectors (A.L.E i) (Dual (A.L.E i) (A.L.V i))
  formEq i := Classical.typeDecidableEq _
  u i := Nat.clog 2 (Nat.card (A.T i))
  w := A.L.bits
  size i := Nat.le_pow_clog (by decide) _
  periods i := faithful_action_periods _ (A.faithful i)
  cap i := (A.order i).trans (Nat.mul_le_mul_left _ (A.width i))
  width := A.width
  count := A.count

theorem InitialFamily.initial : InitialBounds A.panel C :=
  ⟨A.order,fun _ => le_rfl⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

