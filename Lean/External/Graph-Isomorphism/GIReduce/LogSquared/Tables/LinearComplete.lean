module

public import GIReduce.LogSquared.Tables.Irreducible
public import GITheory.LogSquared.Dense.Linear

@[expose] public section

/-!
# Closing the special linear branch of the chain search

The search is unchanged. A failed descent gives an irreducible large
subgroup, hence the whole special linear group by the five-block
argument. Its index one contradicts the failed width test.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}


variable [Finite F]

theorem Obstruction.impossible {cap : ℕ} (o : Obstruction F n cap B r)
    (hr : 10000 ≤ r) : False := by
  let H := o.action.stabilizer o.point
  have hs : Dense.SimpleAction (Dense.natural H) := by
    intro U hu
    exact o.irreducible U fun g hg v hv => hu ⟨g,hg⟩ v hv
  have he := Dense.large_linear H hr o.dimension o.largeOrder hs
  have hi := o.largeIndex
  change B < H.index at hi
  rw [he,Subgroup.index_top] at hi
  exact hi.not_ge ((Nat.one_le_pow _ _ (pow_pos Nat.card_pos o.dim)).trans o.width)

variable [DecidableEq F] {T : Type} [Group T] [DecidableEq T] {d E : ℕ}
    (D : Listing T) (τ : RightAction T (Fin n)) (i : Fin n) (s : CoverTable F)
    (hc : Checked D.elements (special s m)) (hs : Sizes T F m)
    (hd : EmbedsSym d T) (hw : d^32 ≤ B)

def complete (hr : 10000 ≤ r) (he : n^r ≤ E) : Refinement τ i B E :=
  match fromSpecial D τ i s hc hs hd hw (by omega : 4 ≤ r) he with
  | .error o => False.elim (o.impossible hr)
  | .ok C => C

end GI.LogSquared.Star.Linear
