module

public import GIReduce.LogSquared.Tables.ChartFamily
public import GIReduce.LogSquared.Tables.PolarPower
public import GITheory.LogSquared.Polar.Representation

@[expose] public section

/-!
# A polar refinement on the actual quotient

The splitting is used only to prove that the search succeeds. Enumerate
the columns in the original basis, including in the nonsplit cases.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Residual
open GI.Tables GI.LogSquared.Polar GI.LogSquared.Models Module Matrix
open GI.LogSquared.Classical.Twist.Data
variable {F T I : Type} [Field F] [Group T] [Fintype I] [DecidableEq I]
    {n m r B E d : ℕ}

variable (K : Subgroup (GL I F)) (s : CoverTable F) (e : Fin m ≃ I)

def columnList : Listing (I → F) where
  elements := (tuples s.rows m).map (fun x => x ∘ e.symm)
  all y := List.mem_map.mpr ⟨y ∘ e,tuples_all s.all _ _,by funext i; simp⟩

omit [Field F] [Fintype I] [DecidableEq I] in
theorem column_count [Finite F] : (columnList s e).elements.length = Nat.card F ^ m := by
  rw [columnList,List.length_map,tuples_size,s.length]

omit [Fintype I] [DecidableEq I] in
theorem tuple_count [Finite F] (hs : Sizes T F m) :
    (options (columnList s e).elements m).length ≤ (m+1)*Nat.card T^64 := by
  have hp : 0 < (columnList s e).elements.length := by
    rw [column_count]
    exact pow_pos Nat.card_pos _
  apply (count _ hp m).trans
  rw [column_count,← pow_mul]
  exact Nat.mul_le_mul_left _ hs.matrices

variable [Finite F] [DecidableEq F] [DecidableEq T]
    (D : Listing T) (τ : RightAction T (Fin n)) (i : Fin n)

omit [DecidableEq F] [DecidableEq T] in
theorem halves_of_model (H : Model K) (α : RightAction K (Fin n)) :
    Halves (natural K) α i := by
  obtain ⟨l,Z,_,_,w,C,hl,hu,hc⟩ := H.split
  have hd : finrank F (I → F) = Nat.card I := by rw [finrank_pi,Nat.card_eq_fintype_card]
  exact chart_halves (natural K) α i C w.symm hc (by rwa [hd]) (by rwa [hd])

def project (H : Model K) (w : CoverTable K) (hc : Checked D.elements w)
    (hm : 9 ≤ m) (hw : (Nat.card F^m)^2 ≤ B) (hn : B < n)
    (hr : 40008 ≤ r) (he : n^r ≤ E) : Refinement τ i B E := by
  let h : Decoded D.all w := w.result_some hc D.all
  let A : Listing K := ⟨w.rows,w.all⟩
  let α := τ.comap h.readout
  have hd : finrank F (I → F) = m := by
    rw [finrank_pi,← Nat.card_eq_fintype_card,← Nat.card_congr e,Nat.card_fin]
  let C := solve (natural K) α i A (columnList s e) m hd H.form (natural_injective K)
    (by rwa [hd]) (by rw [hd]; exact hw) hn hr (halves_of_model K i H α)
  exact projectRefinement D A h.readout τ i h.onto
    ⟨C.last,C.chain,C.stops,C.leaves.trans he⟩

end GI.LogSquared.Star.Residual
