module

public import GIReduce.LogSquared.Positions.TreePassiveRoundFiniteKernel

@[expose] public section

/-!
# Use only an orthogonal estimate after the characteristic check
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

include c h hf hc in
theorem scan_prime_bound {p w k : ℕ} (C : NaturalCover T p w) (hk : 1 ≤ k)
    (hw : a.1.val.m * Nat.clog 2 (a.1.val.p ^ a.1.val.a) = w)
    (polar : ∀ X, a.2 = .quad X → Nat.card f.ker ≤ Nat.card C.field ^ (C.dimension*k)) :
    Nat.card f.ker ≤ Nat.card C.field ^ (C.dimension*k) := by
  by_cases hn : ∀ X, a.2 ≠ .quad X
  · have hm := a.1.fits.1
    apply (finite_kernel c h f hf hc hn).trans
    apply (width_field C (by omega : 2 ≤ a.1.val.m) hw).trans
    exact Nat.pow_le_pow_right Nat.card_pos (Nat.le_mul_of_pos_right _ hk)
  push Not at hn
  exact polar _ hn.choose_spec

omit [DecidableEq T] [Finite H] [Group.IsPerfect H] in
theorem small_kernel {p w : ℕ} (C : NaturalCover T p w) (hsmall : Nat.card f.ker ≤ 4) :
    Nat.card f.ker ≤ Nat.card C.field ^ (C.dimension*1) := by
  have hd := C.sizes.dimension
  exact hsmall.trans ((Nat.pow_le_pow_left (Finite.one_lt_card (α := C.field)) 2).trans
    (Nat.pow_le_pow_right Nat.card_pos (by omega)))

end Passive

end Mixed
end GI.LogSquared.Positions
end

