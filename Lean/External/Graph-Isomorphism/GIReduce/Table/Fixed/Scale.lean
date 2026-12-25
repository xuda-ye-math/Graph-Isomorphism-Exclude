module

public import GITheory.Table.Fixed.Charge
public import GIReduce.Table.Fixed.Correct
public import GIReduce.Table.Primitive.Scale

@[expose] public section

/-!
# Local costs of the fixed-series computation

L is one common polynomial in the original packet and P. Matrix sizes
may reach the fourth power of the packet. Each question sent by the
local operations still refers to the original numbered base.
-/

namespace GI.Tables.Fixed.Cost

open GI.Faithful GI.Tables.PrimitiveCost

variable {G H : Type} [Group G] [Group H] {s d n m : ℕ}
    (R : Numbered d s G) (r : Rates) (t : Tables.Input G)

abbrev L := B R t r 0

theorem degree : s ≤ L R r t := by
  have := t.header R
  exact le_trans (by omega : s ≤ t.measure R) (packet R t r 0)

theorem rows (hn : n ≤ t.measure R ^ 4) : n ≤ L R r t ^ 4 :=
  le_trans hn (Nat.pow_le_pow_left (packet R t r 0) 4)

theorem gens : s ^ 2 + 1 ≤ L R r t ^ 3 :=
  Size.add (two _ _ _ _) (Nat.pow_le_pow_left (degree _ _ _) _)
    (Nat.one_le_pow _ _ (le_trans (by decide) (two _ _ _ _)))

theorem raw : 2 * s ^ 2 + 1 ≤ L R r t ^ 4 := by
  have h : 2 ≤ L R r t := two R t r 0
  exact Size.add h (Size.mul (Size.one h) (Nat.pow_le_pow_left (degree _ _ _) 2))
    (Nat.one_le_pow _ _ (by omega))

theorem guard (hn : n ≤ t.measure R ^ 4) :
    (n + 1) * (2 * s ^ 2 + 1) * t.measure R ^ r.operation ≤ L R r t ^ 32 := by
  have h : 2 ≤ L R r t := two R t r 0
  have h₁ := Nat.one_le_pow 4 _ (le_trans (by decide : 1 ≤ 2) h)
  exact Size.up h (Size.mul (Size.mul (Size.add h (rows R r t hn) h₁) (raw _ _ _))
    (Size.one (op _ _ _ _))) (by decide)

theorem prepare (hn : n ≤ t.measure R ^ 4) (hm : m ≤ t.measure R ^ 4) :
    let q := OrbitLayer.prepareLimits (R := R) r t n m
    q.work ≤ L R r t ^ 27 ∧ q.calls ≤ L R r t ^ 27 := by
  have h : 2 ≤ L R r t := two R t r 0
  have h₀ : 16 ≤ L R r t := lower R t r 0
  have h₁ := Size.one (show 1 ≤ L R r t by omega)
  have h₄ := Size.one (show 4 ≤ L R r t by omega)
  have h₅ := Size.one (show 5 ≤ L R r t by omega)
  have hfee := Size.one (op R t r 0)
  have hrows := rows R r t hm
  have hsq : m ^ 2 ≤ L R r t ^ 8 := by
    rw [show 8 = 4 * 2 from rfl, Nat.pow_mul]
    exact Nat.pow_le_pow_left hrows _
  have hu : OrbitLayer.prepareUnits n m s ≤ L R r t ^ 10 :=
    Size.mul (Size.plus h (Size.add h (rows R r t hn) hrows) h₁) (raw R r t)
  have he := Size.plus h (Size.mul (Size.mul h₅ (gens R r t)) hfee)
    (Size.mul h₅ (bound R t r 0 15))
  exact ⟨Size.plus h (Size.mul (Size.mul hsq hu) hfee) (Size.mul hsq he),
    Size.up h (Size.mul hsq h₄) (by decide)⟩

theorem abelian (hn : n ≤ t.measure R ^ 4) (hm : m ≤ t.measure R ^ 4) (x : ℕ) :
    let q := OrbitLayer.abelianLimits (R := R) r t n m ⟨x,x,L R r t ^ 13⟩
    q.work ≤ L R r t ^ 32 + m * x ∧ q.calls ≤ L R r t ^ 32 + m * x := by
  have h : 2 ≤ L R r t := two R t r 0
  have hr := rows R r t hm
  have he := prepare R r t hn hm
  have hg := Size.mul (Size.mul hr (gens R r t)) (Size.one (op _ _ _ _))
  dsimp only [OrbitLayer.abelianLimits]
  rw [Nat.mul_add m _ x, Nat.mul_add m _ x, ← Nat.add_assoc]
  exact ⟨Nat.add_le_add_right (Size.plus h hg (Size.mul hr he.1)) _,
    Nat.add_le_add_right (Size.up h (Size.mul hr he.2) (by decide)) _⟩

end GI.Tables.Fixed.Cost
