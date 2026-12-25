module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Exact

@[expose] public section

/-! # Matching the actual programs for the four classical models -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual MatchPlay RelativeCosetPlay
variable {n B E r : ℕ} (a : Deck) (τ : RightAction a.G (Fin n)) (i : Fin n)
    (d : Presentation) (b : Alphabet d) (f : d.G →* a.G)

variable {k : ℕ} (u : Format)

theorem special_matches (hc : Checked a.rows (special u.table k))
    (e : Decoded a.all (sl u k).table)
    (hw : (Nat.card u.K ^ k)^2 ≤ B) (hn : B < n) (hr : 40008 ≤ r) (he : n^r ≤ E) :
    Matches a τ i (sl u k) (double u k) e.readout r
      (projectSpecial u.table (destination a) τ i hc hw hn hr he) := by
  let _ : Finite (double u k).X := inferInstanceAs (Finite (PairSpace u.K k))
  have h : Nat.card (PairSpace u.K k) ≤ B := by
    rw [PairSpace,Nat.card_prod,Nat.card_fun,Nat.card_fin,← sq]
    exact hw
  exact matches_search a τ i (sl u k) (double u k) e.readout e.onto h he
    (paired_witness _ _ hw hn hr)

open Module

theorem polar_matches (p : PolarData u k) (H : Polar.Model p.K)
    (hc : Checked a.rows p.table) (e : Decoded a.all p.table) (hm : 9 ≤ k)
    (hw : (Nat.card u.K ^ k)^2 ≤ B) (hn : B < n) (hr : 40008 ≤ r) (he : n^r ≤ E) :
    Matches a τ i p.group p.letters e.readout r
      (Star.Residual.project p.K u.table p.index (destination a) τ i H p.table hc hm hw hn hr he) := by
  let _ : Finite p.letters.X := inferInstanceAs (Finite (p.I → u.K))
  have hd : finrank u.K (p.I → u.K) = k := by
    rw [finrank_pi,← Nat.card_eq_fintype_card,← Nat.card_congr p.index,Nat.card_fin]
  have h : Nat.card (p.I → u.K) ≤ B := by
    rw [Nat.card_fun,← Nat.card_congr p.index,Nat.card_fin]
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hw
  obtain ⟨P⟩ := H.form
  have w := witness (Polar.natural p.K) (τ.comap e.readout) i P (Polar.natural_injective p.K)
    (by rwa [hd]) (by rw [hd]; exact hw) hn hr (halves_of_model p.K i H _)
  rw [hd] at w
  exact matches_search a τ i p.group p.letters e.readout e.onto h he w

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
