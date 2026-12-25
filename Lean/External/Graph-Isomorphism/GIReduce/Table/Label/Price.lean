module

public import GIReduce.Table.Label.Run
public import GITheory.Table.Label.Volume

@[expose] public section

/-!
# Price of a sparse label visit

The same scale W bounds the packet, elementary operations, expanded
lists, subgroup names, and the terminal data. The multiplicative charge
is the structural node count times the current table volume. For an
arbitrary reply service this bounds local work and request counts
simultaneously. Every request has the same packet bound.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d W : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G} {M K : Subgroup H}

def Scheme.BoundedBy (d W : ℕ) : {M K : Subgroup H} → Scheme H M K → Prop
  | _, _, .point p => p.BoundedBy d W
  | _, _, .group n _ low high => n.gens.length ≤ W ∧ BoundedBy d W low ∧ BoundedBy d W high
  | _, _, .refine e child => e.lower.gens.length ≤ W ∧ e.upper.gens.length ≤ W ∧
      e.reps.length ≤ W ∧ BoundedBy d W child

def price (W n v : ℕ) := n * W ^ 34 * v

theorem price_add (W a b v : ℕ) : price W (a + b) v = price W a v + price W b v := by
  rw [price, price, price, Nat.add_mul, Nat.add_mul]

theorem price_mul (W a b v : ℕ) : price W a (b * v) = price W (b * a) v := by
  rw [price,price,← Nat.mul_assoc,Nat.mul_comm (a * W ^ 34),← Nat.mul_assoc]

theorem price_mono (W n : ℕ) {a b : ℕ} (h : a ≤ b) : price W n a ≤ price W n b :=
  Nat.mul_le_mul_left _ h

theorem price_one (W : ℕ) {v : ℕ} (h : 1 ≤ v) : W ^ 34 ≤ price W 1 v := by
  rw [price,Nat.one_mul]
  exact Nat.le_mul_of_pos_right _ h

def Worker.Priced (f : Replies R r t) (call : Worker R r t H I J) (W : ℕ) (D : Scheme H M K) :=
  ∀ (L : Side H I) (B : Side H J) (c : Grid H I J),
    L.rows.length * D.expansion ≤ W → B.rows.length * D.expansion ≤ W → Small s c →
    Query.Within (fun q => q.val.measure R) f (call L B c)
      ⟨price W D.nodes (L.volume B), price W D.nodes (L.volume B), W ^ 26⟩

theorem Side.original_bound (L : Side H I) (D : Scheme H M K)
    (hl : L.rows.length * D.expansion ≤ W) : L.rows.length ≤ W :=
  (Nat.le_mul_of_pos_right _ D.expansion_pos).trans hl

variable (S : Scope R H) (h : Scale R r t W) (hd : 1 ≤ d) (f : Replies R r t)

include h in
theorem Point.priced (p : Point M K) (hp : p.BoundedBy d W) :
    Worker.Priced f (p.solve (I := I) (J := J) S r t hd) W (.point p) := by
  intro L B c hl hb hc
  have he := price_one W (L.volume_pos B)
  exact Charges.raise (p.solve_within S h hp hd f L B c
    (L.original_bound _ hl) (B.original_bound _ hb) hc)
    he ((Nat.pow_le_pow_right h.one (by decide : 6 ≤ 34)).trans he) le_rfl

end GI.Tables.Label
