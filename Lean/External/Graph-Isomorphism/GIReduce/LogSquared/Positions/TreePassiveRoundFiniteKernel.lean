module

public import GIReduce.LogSquared.Positions.TreePassiveRoundActualAxes
public import GIReduce.LogSquared.Positions.TreePassiveRoundScanBound

@[expose] public section

/-!
# The size argument is independent of the computed table of the central extension
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.LogSquared.Models
variable {T H : Type} [Group T] [DecidableEq T] [Group H] [Finite H] [Group.IsPerfect H]
    {u : List T} {hu : ∀ x, x ∈ u} {a : GI.LogSquared.Models.Answer u.length}
    (c : CoverFacts) (h : Ready hu a) (f : H →* T) (hf : Surjective f)
    (hc : f.ker ≤ center H)

/- Only the proof of the numerical bound uses a finite listing of H.
The executable enumeration starts from generators and a bound on its order. -/
include c h hf hc in
theorem finite_kernel (hn : ∀ X, a.2 ≠ .quad X) :
    Nat.card f.ker ≤ a.1.val.p ^ a.1.val.a := by
  classical
  let _ := Fintype.ofFinite H
  let t : CoverTable H := ⟨Finset.univ.toList,by simp,Finset.nodup_toList _⟩
  exact scan_kernel t f hf hc c h hn

omit [DecidableEq T] in
theorem width_field {p w m q : ℕ} (C : NaturalCover T p w) (hm : 2 ≤ m)
    (hw : m * Nat.clog 2 q = w) :
    q ≤ Nat.card C.field ^ C.dimension := by
  have hh : 1 < Nat.card C.field := Finite.one_lt_card
  have hb : 2^Nat.clog 2 (Nat.card C.field) ≤ Nat.card C.field^2 :=
    (Binary.pow_clog_le hh).trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ hh)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    q^2 ≤ (2^Nat.clog 2 q)^2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ ≤ (2^Nat.clog 2 q)^m := Nat.pow_le_pow_right (by positivity) hm
    _ = (2^Nat.clog 2 (Nat.card C.field))^C.dimension := by
      rw [← pow_mul,← pow_mul,mul_comm _ m,mul_comm _ C.dimension,hw,C.cost]
    _ ≤ (Nat.card C.field^2)^C.dimension := Nat.pow_le_pow_left hb _
    _ = _ := by rw [← pow_mul,← pow_mul,mul_comm]

end Passive

end Mixed
end GI.LogSquared.Positions
end

