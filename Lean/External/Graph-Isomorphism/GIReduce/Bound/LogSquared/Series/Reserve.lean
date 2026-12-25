module

public import GIReduce.Bound.LogSquared.Series.Abelian

@[expose] public section

/-!
# A common recurrence with two independent numerical scales
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Series
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

variable {W A : ℕ} (m : Meter) (r : Rates)

structure Reserve (m : Meter) (r : Rates) (W fee A : ℕ) : Prop where
  min : 16 ≤ A
  rows : W ≤ A
  unit : m.read fee 0 ≤ A
  triple : m.read (4*fee) 3 ≤ A
  terminal : m.read fee 1 ≤ A
  merge : m.read (Labels.effort r W fee) (Factors.calls r W) ≤ A

namespace Reserve

variable {m r fee} (b : Reserve m r W fee A)
include b

theorem two : 2 ≤ A := (by decide : 2 ≤ 16).trans b.min

theorem small : m.read fee 0 ≤ A^32 :=
  b.unit.trans (Nat.le_self_pow (by decide) _)

theorem prepare (hn : n ≤ W^4) :
    m.read fee 0 + n^2*m.read (4*fee) 3 ≤ A^10 := by
  have hn' := hn.trans (Nat.pow_le_pow_left b.rows _)
  have hs := Nat.pow_le_pow_left hn' 2
  rw [← Nat.pow_mul] at hs
  exact Size.plus b.two (Size.one b.unit) (Size.mul hs (Size.one b.triple))

theorem branch (hn : n ≤ W^4) : m.read fee 0 + n * A^10 ≤ A^32 :=
  Size.up b.two (Size.plus b.two (Size.one b.unit)
    (Size.mul (hn.trans (Nat.pow_le_pow_left b.rows _)) (le_refl (A^10)))) (by decide)

theorem last (hn : n ≤ W^4) :
    m.read ((n+1)*fee) n ≤ A^34 := by
  have he : m.read ((n+1)*fee) n ≤ (n+1)*m.read fee 1 := by
    cases m
    · exact le_rfl
    change n ≤ (n+1)*1
    rw [Nat.mul_one]
    exact Nat.le_succ _
  exact he.trans (Size.up b.two (Size.mul (Size.plus b.two
    (hn.trans (Nat.pow_le_pow_left b.rows _)) (Size.one ((by decide : 1 ≤ 2).trans b.two)))
    (Size.one b.terminal)) (by decide))

end Reserve


end GI.LogSquared.Wide.Series
end
