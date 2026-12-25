module

public import GIReduce.LogSquared.Positions.TreeDualCutoff

@[expose] public section

/-!
# Supply the initial passive family with the proved order budget
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open GI.FiniteAlgebra
variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] (L : Local T) [∀ i, Finite (L.E i)]
    {p r : ℕ}

def initial (main : CFSG)
    (hc : ∀ i, CharP (L.E i) p) (hf : ∀ i, Function.Injective (Test.matrix (L.act i)))
    (hr : 0 < r) (hn : Fintype.card I + 1 ≤ 2^r) (hw : ∀ i, L.bits i ≤ r)
    (hs : ∀ i, Small (sectionBits r) (T i))
    (hm : ∀ i, IsSemisimpleModule (Family.algebra (Test.matrix (L.act i))) (L.V i)) :
    InitialFamily p r smallRate where
  I := I
  T := T
  L := L
  prime := hc
  faithful := hf
  positive := hr
  count := hn
  width := hw
  small i := (hs i).at_eighth
  order i := by
    have := hm i
    have : Finite (L.V i) := Module.finite_of_finite (L.E i)
    rw [Nat.card_congr (MonoidHom.ofInjective (hf i)).toEquiv]
    exact cutoff main (Test.matrix (L.act i)) hr (hs i) (hw i)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

