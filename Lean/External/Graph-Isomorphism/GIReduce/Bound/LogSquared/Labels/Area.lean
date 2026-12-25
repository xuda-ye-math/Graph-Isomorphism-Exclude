module

public import GIReduce.Bound.LogSquared.Labels.Natural

@[expose] public section

/-!
# A polynomial search allowance for the two columns

Keep the size argument separate from the old group-order estimate.
The number of calls will be bounded by a power of N alone.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Labels
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)

open GI.ChiefStep GI.Tables.Fixed GI.Tables.Fixed.Joint
open GI.Tables.Label.Decode
variable {H : Type} [Group H] {x : Joint.Section d s H}
    (z : LettersFactor x) (hd : 5 ≤ d) (hx : 1 < x.degree)
open GI.Tables.Label

private theorem letters {a t : ℕ} (hn : 16 ≤ N) (ha : a ≤ 3 * Nat.clog 2 N)
    (ht : 1 < t) (hs : t ≤ N ^ 4) :
    Label.allowance (2 * a) (20 * (1 + Nat.clog 2 t)) ≤ N ^ Joint.exponent := by
  have h₂ : 2 ≤ N := by omega
  have hh := (Binary.pow_clog_le ht).trans (Size.mul (Size.one h₂) hs)
  have hl : 2 ^ (1 + Nat.clog 2 t) ≤ N ^ 6 := by
    rw [Nat.pow_add]
    exact Size.mul (Nat.pow_le_pow_left h₂ 1) hh
  have hw := Nat.pow_le_pow_left hl 20
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (1 + Nat.clog 2 t)] at hw
  rw [Label.allowance,Nat.pow_add,Nat.mul_comm 3 (20 * _),Nat.pow_mul 2 (20 * _)]
  rw [Joint.exponent,Nat.pow_add N 36,Nat.pow_mul N (6*20) 3]
  exact Nat.mul_le_mul (Shape.clusters hn ha) (Nat.pow_le_pow_left hw 3)

theorem area (hn : 16 ≤ N) (hs : Factor.ShortPower x.B x.U N) (ht : x.n ≤ N^4) :
    Label.allowance (columns z hd hx).m (columns z hd hx).width ≤ N^Joint.exponent := by
  let : IsSimpleGroup (Alt z.v) := alternatingGroup.isSimpleGroup z.enough
  let : Group.IsPerfect (Alt z.v) := GI.Alternating.perfect z.enough
  exact letters hn (x.width z.coordinates hs)
    (hx.trans_le (x.orbits.layer.count_le x.a)) ht

end GI.LogSquared.Wide.Labels
end
