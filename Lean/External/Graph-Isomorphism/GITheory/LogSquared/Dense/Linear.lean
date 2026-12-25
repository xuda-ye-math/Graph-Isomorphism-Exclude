module

public import GITheory.LogSquared.Dense.Intervals

@[expose] public section

/-!
# Elementary large-subgroup exclusion for the special linear group

An irreducible subgroup of sufficiently small index is the whole
special linear group. Only the range above twice the leaf exponent
is needed. Neither maximal-subgroup data nor a further classification
assumption occurs in this statement.
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F : Type} [Field F] {a b k n r t : ℕ}
open Matrix
open scoped MatrixGroups
variable {c d : ℕ}

theorem large_linear [Finite F] (H : Subgroup SL(n,F))
    (hr : 10000 ≤ r) (hn : 2*r < n) (hi : H.index^r < Nat.card SL(n,F))
    (hs : SimpleAction (natural H)) : H = ⊤ := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hu := Nat.card_le_card_of_injective (fun x : SL(n,F) => x.val)
    (fun _ _ h => Subtype.ext h)
  rw [Matrix.card_matrix,Nat.card_fin] at hu
  let k := n / 40
  let a := n - 8*k
  have ht := room Nat.card_pos hr hn (hi.trans_le hu) (rfl : k = n/40)
  obtain ⟨f,hf,hg⟩ := Block.consecutive H (a := a) (by omega) (by omega) ht
  apply full_group H hs hf
  rw [Fintype.card_fin]
  omega

end GI.LogSquared.Dense
