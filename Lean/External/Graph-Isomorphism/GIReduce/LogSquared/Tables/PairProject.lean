module

public import GIReduce.LogSquared.Tables.PairWitness
public import GIReduce.LogSquared.Tables.PolarProject

@[expose] public section

/-!
# Searching on the linear cover without recursively finding a change of basis
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Residual
open GI.Tables GI.LogSquared.Models GI.LogSquared.Dense Matrix
open scoped MatrixGroups

variable {F : Type} [Field F] {m k n B E r : ℕ}

open GI.LogSquared.Classical.Twist.Data
variable {T : Type} [Group T] (s : CoverTable F)

def pairList (m : ℕ) : Listing (PairSpace F m) where
  elements := (tuples s.rows m).product (tuples s.rows m)
  all _ := List.mem_product.mpr ⟨tuples_all s.all _ _,tuples_all s.all _ _⟩

variable [Finite F]

theorem pair_count (hs : Sizes T F m) :
    (options (pairList s m).elements m).length ≤ (m+1)*(Nat.card T^64)^2 := by
  have ha : (pairList s m).elements.length = (Nat.card F^m)^2 := by
    change ((tuples s.rows m) ×ˢ (tuples s.rows m)).length = _
    rw [List.length_product,tuples_size,s.length,sq]
  apply (count _ (by rw [ha]; exact pow_pos (pow_pos Nat.card_pos _) _) m).trans
  rw [ha,← pow_mul,mul_comm 2 m,pow_mul,← pow_mul _ m m]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs.matrices _)

variable [DecidableEq F] [DecidableEq T] (D : Listing T) (τ : RightAction T (Fin n)) (i : Fin n)

def projectSpecial (hc : Checked D.elements (special s m)) (hw : (Nat.card F^m)^2 ≤ B)
    (hn : B < n) (hr : 40008 ≤ r) (he : n^r ≤ E) : Refinement τ i B E := by
  let h : Decoded D.all (special s m) := (special s m).result_some hc D.all
  let A := Linear.specialList s m
  have hw' : Nat.card (PairSpace F m) ≤ B := by
    rw [PairSpace,Nat.card_prod,Nat.card_fun,Nat.card_fin,← sq]
    exact hw
  let C := search A (τ.comap h.readout) i (paired F m) hw' (pairList s m)
    (paired_witness _ _ hw hn hr)
  exact projectRefinement D A h.readout τ i h.onto
    ⟨C.last,C.chain,C.stops,C.leaves.trans he⟩

end GI.LogSquared.Star.Residual
