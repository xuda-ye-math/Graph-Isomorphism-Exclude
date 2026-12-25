module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Series
public import GIReduce.Table.Label.Scale

@[expose] public section

/-!
# A common price for the abelian steps

The two scale inequalities concern the packet and the local operation
price. No bound on a nonabelian service enters the estimates. The same
scale applies when the class of the presentation exceeds the class of
the row image.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s k W n m i j a b : ℕ}
    {R : Numbered k s G} {r : Rates} {t : Tables.Input G} {K : Subgroup H}

def bill (W x : ℕ) : Query.Limits := ⟨x, x, W ^ 13⟩

def Metered (t : Tables.Input G) (f : Replies R r t) (W depth c : ℕ)
    (next : Solver R r t K) : Prop :=
  ∀ {n : ℕ} (ρ : RightAction H (Fin n)) (hb : K ≤ ρ.toPerm.ker) (z : Cells H n),
    1 ≤ n → n ≤ t.measure R ^ 4 → SmallCells s z →
      Query.Within (fun q => q.val.measure R) f (next ρ hb z)
        (bill W (charge W n depth c))

theorem Metered.mono {f : Replies R r t} {next : Solver R r t K}
    (h : Metered t f W i a next) (hi : i ≤ j) (hc : a ≤ b) :
    Metered t f W j b next := by
  intro n ρ hb z hpos hn hz
  have hu : charge W n i a ≤ charge W n j b :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.succ_le_succ hi) hc))
  exact Charges.raise (h ρ hb z hpos hn hz) hu hu le_rfl

namespace Abelian

variable (h : Label.Scale R r t W)

include h

theorem rows (hn : n ≤ t.measure R ^ 4) : n ≤ W ^ 4 :=
  hn.trans (Nat.pow_le_pow_left h.packet _)

theorem square (hn : n ≤ t.measure R ^ 4) : n ^ 2 ≤ W ^ 8 := by
  rw [show 8 = 4 * 2 from rfl, Nat.pow_mul]
  exact Nat.pow_le_pow_left (rows h hn) _

theorem guard (hn : n ≤ t.measure R ^ 4) :
    (n + 1) * (2 * s ^ 2 + 1) * t.measure R ^ r.operation ≤ W ^ 32 := by
  have ha := Size.plus h.two (rows h hn) (Size.one h.one)
  exact Size.up h.two (Size.mul (Size.mul ha h.raw) (Size.one h.operation)) (by decide)

theorem prepare (hn : n ≤ t.measure R ^ 4) (hm : m ≤ t.measure R ^ 4) :
    let q := OrbitLayer.prepareLimits (R := R) r t n m
    q.work ≤ W ^ 27 ∧ q.calls ≤ W ^ 27 := by
  have h₄ := Size.one (show 4 ≤ W from le_trans (by decide) h.lower)
  have h₅ := Size.one (show 5 ≤ W from le_trans (by decide) h.lower)
  have hfee := Size.one h.operation
  have hu : OrbitLayer.prepareUnits n m s ≤ W ^ 10 :=
    Size.mul (Size.plus h.two (Size.add h.two (rows h hn) (rows h hm)) (Size.one h.one)) h.raw
  have he := Size.plus h.two (Size.mul (Size.mul h₅ h.gens) hfee) (Size.mul h₅ (h.fee 15))
  have hsq := square h hm
  exact ⟨Size.plus h.two (Size.mul (Size.mul hsq hu) hfee) (Size.mul hsq he),
    Size.up h.two (Size.mul hsq h₄) (by decide)⟩

theorem pair (hn : n ≤ t.measure R ^ 4) (hm : m ≤ t.measure R ^ 4) (x : ℕ) :
    let q := OrbitLayer.abelianLimits (R := R) r t n m (bill W x)
    q.work ≤ W ^ 32 + m * x ∧ q.calls ≤ W ^ 32 + m * x := by
  have hr := rows h hm
  have he := prepare h hn hm
  have hg := Size.mul (Size.mul hr h.gens) (Size.one h.operation)
  dsimp only [OrbitLayer.abelianLimits, bill]
  rw [Nat.mul_add m _ x, Nat.mul_add m _ x, ← Nat.add_assoc]
  exact ⟨Nat.add_le_add_right (Size.plus h.two hg (Size.mul hr he.1)) _,
    Nat.add_le_add_right (Size.up h.two (Size.mul hr he.2) (by decide)) _⟩

end Abelian
end GI.Vector.Homogeneous.Terminal.Row
