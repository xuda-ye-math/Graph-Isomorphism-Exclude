module

public import GIReduce.Table.Fixed.Scale

@[expose] public section

/-!
# Common limits and the terminal price
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.Tables.Fixed.Cost GI.Tables.PrimitiveCost

variable {G H : Type} [Group G] [Group H] {s d n : ℕ}
    {R : Numbered d s G} (S : Scope R H) {r : Rates} (t : Tables.Input G) (hd : 1 ≤ d)
    {K : Subgroup H} (f : Replies R r t)

def bill (R : Numbered d s G) (r : Rates) (t : Tables.Input G) (x : ℕ) : Query.Limits :=
  ⟨x, x, L R r t ^ 13⟩

def Metered (depth c : ℕ) (next : Solver R r t K) :=
  ∀ {n : ℕ} (ρ : RightAction H (Fin n)) (hb : K ≤ ρ.toPerm.ker) (z : Cells H n),
    1 ≤ n → n ≤ t.measure R ^ 4 → SmallCells s z →
      Query.Within (fun q => q.val.measure R) f (next ρ hb z)
        (bill R r t (charge (L R r t) n depth c))

omit [Group H] in
theorem diagonal_compact {c : Cells H n} (hc : SmallCells s c) :
    ∀ z ∈ diagonalCells c, Compact s z := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
  exact hc _ _

theorem terminal_metered : Metered t f 0 1 (terminal S r t hd) := by
  intro n ρ hb c hpos hn hc
  have h := S.impose_within r t hd _ f (diagonal_compact hc)
  rw [diagonalCells, List.length_map, List.length_finRange] at h
  have h₂ : 2 ≤ L R r t := two R t r 0
  have hr := rows R r t hn
  have hfee := Size.one (op R t r 0)
  have ha := Size.plus h₂ hr (Size.one h₂)
  have he := Size.plus h₂ (Size.mul (Size.mul ha (gens R r t)) hfee) (Size.mul ha (bound R t r 0 15))
  have hl := Size.plus h₂ hr (Size.one (show 1 ≤ L R r t by omega))
  exact Charges.raise h
    ((Size.up h₂ he (by decide : 22 ≤ 34)).trans (charge_start hpos))
    ((Size.up h₂ hl (by decide : 5 ≤ 34)).trans (charge_start hpos))
    (Nat.pow_le_pow_left (packet R t r 0) _)

namespace Factor

open GI.ChiefStep


open scoped Classical in
noncomputable def radix (K U : Subgroup H) [K.Normal] := if IsMulCommutative (sectionGroup K U) then
  Nat.card (sectionGroup K U) else 0

end Factor

end GI.Tables.Fixed
