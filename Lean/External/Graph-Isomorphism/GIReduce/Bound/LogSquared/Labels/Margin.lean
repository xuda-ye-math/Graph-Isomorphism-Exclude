module

public import GIReduce.Bound.LogSquared.Labels.Extend

@[expose] public section

/-!
# Space for two columns of natural labels

The top bound and its index are unchanged. Only the local degree,
the length of the generator list and the packet size need extra room.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Labels
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)

def allowance (d N : ℕ) := 6*d*Nat.clog 2 N

structure Margin (S : Split R) (F : Frame j) (c : Rules) (w u N : ℕ) : Prop where
  fits : SplitFrame.Fits S F c w u N (Wide.width d w)
  square : (allowance d N)^2 ≤ N
  degree : S.t+1+allowance d N ≤ (F.maxLog+1)*c.base.eval (d+2) (Nat.clog 2 j.measure+1)
  bits : (2*N)^42 ≤ c.prices.bits.eval (scale d) j.measure
  cap : Gate.Cap j (2*N) u

variable {S} (h : Margin S F c w u N) (Z : LocalBase d)
    (hz : Z.degree ≤ allowance d N)

include h hz in
theorem enough : SplitFrame.Fits (extend S Z) F c w u (2*N) (Wide.width d w) := by
  have hp := h.fits
  have hs := (Nat.pow_le_pow_left hz 2).trans h.square
  have hd := (Nat.le_self_pow (by decide : 2 ≠ 0) Z.degree).trans hs
  have hn := Nat.le_mul_of_pos_left N (by decide : 0 < 2)
  refine ⟨hp.limit,hp.min.trans hn,?_,hp.rows.trans hn,?_,h.bits,?_,?_,?_,h.cap⟩
  · have := hp.degree
    omega
  · exact (length Z R).trans ((Nat.add_le_add hp.generators hs).trans_eq (two_mul N).symm)
  · rw [top]
    exact hp.top
  · apply le_trans _ h.degree
    change S.t + Z.degree + 1 ≤ _
    omega
  · rw [top]
    exact hp.index

end GI.LogSquared.Wide.Labels
end
