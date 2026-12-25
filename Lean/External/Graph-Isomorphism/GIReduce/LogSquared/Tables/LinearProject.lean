module

public import GIReduce.LogSquared.Tables.LinearSearch

@[expose] public section

/-!
# Running the descent on a recognized special linear cover

The starting degree bound is derived from the vector bound of the
verified model. A successful chain is projected to the listed simple
group, with the leaf budget measured in the original action.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}

variable [Finite F] [DecidableEq F] {T : Type} [Group T] [DecidableEq T] {d E : ℕ}
    (D : Listing T) (τ : RightAction T (Fin n)) (i : Fin n) (s : CoverTable F)
    (hc : Checked D.elements (special s m)) (hs : Sizes T F m)
    (hd : EmbedsSym d T) (hw : d^32 ≤ B) (hr : 4 ≤ r)

def fromSpecial (he : n^r ≤ E) :
    Except (Obstruction F n m B r) (Refinement τ i B E) := by
  let h : Decoded D.all (special s m) := (special s m).result_some hc D.all
  let α := τ.comap h.readout
  have hb : (Nat.card F^m)^2 ≤ B :=
    (Nat.pow_le_pow_left (hs.vectors hd) 2).trans ((pow_mul d 16 2).ge.trans hw)
  match reduce s hr i (le_refl m) hb α with
  | .error o => exact .error o
  | .ok C =>
    have hx : (α.stabilizer i).index ≤ n :=
      (Service.stab_bound α i).trans_eq (Nat.card_fin n)
    exact .ok (projectRefinement D (specialList s m) h.readout τ i h.onto
      ⟨C.last,C.chain,C.stops,C.leaves.trans ((Nat.pow_le_pow_left hx r).trans he)⟩)

def lowRank (he : n^r ≤ E) (hm : m ≤ 2*r) : Refinement τ i B E :=
  match fromSpecial D τ i s hc hs hd hw hr he with
  | .error o => False.elim (o.dimension.not_ge (o.le.trans hm))
  | .ok C => C

end GI.LogSquared.Star.Linear
