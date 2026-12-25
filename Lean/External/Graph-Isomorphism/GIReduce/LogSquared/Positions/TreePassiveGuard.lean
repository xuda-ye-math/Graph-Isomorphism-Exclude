module

public import GIReduce.LogSquared.Positions.TreePassiveZero

@[expose] public section

/-!
# Test for zero by coordinates and return a unit without new recursive requests
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {F V C S I : Type} [Field F] [Group S] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {m : ℕ} (a : Basis (Fin m) F C) (x y : V)

variable {X : Type} [Fintype X] [DecidableEq X] [DecidableEq S] (D : Service.Domain S X)
    (s : List S) (hs : listGroup s = ⊤) {p k n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    [DecidableEq F] (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F V)
    {I : Type} {Z : I → Type} (w : Query Z (Stack.Reply (mixedSet R.action C x y)))

def zeroTest (v : V) := (List.finRange n).all fun i => decide (b.coord i v = 0)

omit [DecidableEq S] in
theorem zeroTest_iff (v : V) : zeroTest b v ↔ v = 0 := by
  simp only [zeroTest,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]
  exact ⟨fun h => b.ext_elem fun i => by rw [map_zero,Finsupp.zero_apply]; exact h i,
    fun h i => by rw [h,map_zero]⟩

include hs in
def checked : Query Z (Corrected R x y) :=
  if hx : zeroTest b x then
    if hy : zeroTest b y then
      .done (by rw [(zeroTest_iff b x).mp hx,(zeroTest_iff b y).mp hy]; exact bothZero R D s hs)
    else .done (mismatch R x y (fun h =>
      hy ((zeroTest_iff b y).mpr (h.mp ((zeroTest_iff b x).mp hx)))))
  else if hy : zeroTest b y then
    .done (mismatch R x y (fun h =>
      hx ((zeroTest_iff b x).mpr (h.mpr ((zeroTest_iff b y).mp hy)))))
  else w.bind fun q => .done (correct R a x y d (Coordinates.fromBasis b) q)

include hs in
theorem checked_requests (g : ∀ i, Z i) :
    (checked R a x y D s hs d b w).requests g =
      if zeroTest b x || zeroTest b y then [] else w.requests g := by
  unfold checked
  by_cases hx : zeroTest b x <;> by_cases hy : zeroTest b y <;> simp [hx,hy,Query.requests]

end Passive

end Mixed
end GI.LogSquared.Positions
end

