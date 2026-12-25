module

public import GIReduce.LogSquared.Tables.Fix
public import GIReduce.LogSquared.Tables.Solve

@[expose] public section

/-!
# Two effective refinements

Use one point of the row action if its degree fits the width bound.
For a small group relative to the number of rows, use every point of
a supplied faithful action instead. Neither choice requires knowing
a subgroup of maximum order.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Tables

variable {T G : Type} [Group T] [Group G]
variable {B E m w : ℕ} (D : Listing T) (τ : RightAction T (Fin m)) (i : Fin m)

structure Refinement (τ : RightAction T (Fin m)) (i : Fin m) (B E : ℕ) where
  last : Node T
  chain : Chain B last
  stops : last.group ≤ τ.stabilizer i
  leaves : last.group.index ≤ E

def direct (hb : m ≤ B) (he : m ≤ E) : Refinement τ i B E where
  last := fixed τ [i]
  chain := fixChain D τ ((Nat.card_fin m).le.trans hb) [i]
  stops := fun g hg => (fixed_iff τ [i] g).mp hg i List.mem_cons_self
  leaves := by
    have h := fixed_step τ i []
    change (fixed τ [i]).group.relIndex ⊤ ≤ _ at h
    rw [Subgroup.relIndex_top_right,Nat.card_fin] at h
    exact h.trans he

variable (α : RightAction T (Fin w)) (ha : Function.Injective α.toPerm)

include ha in
theorem base_exact : (fixed α (List.finRange w)).group = ⊥ := by
  apply bot_unique
  intro g hg
  have h := (fixed_iff α _ g).mp hg
  have he := (α.ker_iff_fixed g).mpr fun j => h j (List.mem_finRange j)
  rwa [MonoidHom.ker_eq_bot _ ha] at he

def fullBase (hb : w ≤ B) (he : Nat.card T ≤ E) : Refinement τ i B E where
  last := fixed α (List.finRange w)
  chain := fixChain D α ((Nat.card_fin w).le.trans hb) (List.finRange w)
  stops := (base_exact α ha).le.trans bot_le
  leaves := by rw [base_exact α ha,Subgroup.index_bot]; exact he

end GI.LogSquared.Star
