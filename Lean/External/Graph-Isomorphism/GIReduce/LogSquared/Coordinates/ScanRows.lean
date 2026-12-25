module

public import GIReduce.LogSquared.Coordinates.OriginalRows

@[expose] public section

/-! # Extract the deterministic orbit order from a successful covector scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Models GI.FiniteAlgebra Module
open Matrix GI.ClassicalGroup
open _root_.CFSG.Open GI.Simple.ClassicalBridge
open scoped MatrixGroups

namespace Readout

variable {T E X : Type} [Group T] [Field E] [DecidableEq E]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} (Q : ProjectiveRight E J X)
variable {K : Type} [Field K] [Algebra E K]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {Q} (hJ : GI.Simple.inner T ≤ J) (hi : Absolute K Q (innerAction hJ))
    (hd : 2 ≤ finrank E X) (hp : (p : K) ≠ 0)
    (D : Inputs Q)

open TensorIndex

theorem scanRows {H : Subgroup (MulAut PSL(n+2,F))}
    {R : ProjectiveRight E H X} {hiH : GI.Simple.inner PSL(n+2,F) ≤ H}
    (hn : 1 ≤ n) (hs : Splits (dualAction R) (innerMap hiH))
    (w : CoverTable SL(n+2,F)) (l : Dual (ZMod p) F)
    {v : List X} (hv : Spans E v) (s : List (Dual E X)) (t : List H)
    {x : Dual E X} {xs : List (Dual E X)} (hx : x ≠ 0)
    (e : covectors hn hs w.all l (labels n) hv s t (finrank E X) = some (x,xs)) :
    orbitRows R t x ((finrank E X)^42) = xs := by
  let _ := formEq hv
  let _ := perfect_cover F hn
  unfold covectors construct at e
  obtain ⟨y,_,hy⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hy
  exact (fromSearch R t _ _ hx _
    (hv.image (Dual.eval E X) (bijective_dual_eval E X).2)).symm

end Readout
end GI.LogSquared.Coordinates.Native
end
