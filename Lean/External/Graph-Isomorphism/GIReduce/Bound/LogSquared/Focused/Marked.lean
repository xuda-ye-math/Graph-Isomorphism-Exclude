module

public import GIReduce.Bound.LogSquared.Focused.Cell
public import GIReduce.Bound.LogSquared.Focused.Gather

@[expose] public section

/-!
# Cost of a complete marked comparison

The extra label is absorbed in a single square. The final table
adds one more slot, regardless of the number of nonempty entries.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Focused
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

open GI.Faithful.Linked
variable {G Q B : Type} [Group G] [Group Q] {s m n k a l W work calls fee : ℕ}
    {R : Numbered d s G} {t : Linked.Input d m s k n G Q}

variable (P : TablesAt F c w u N work calls)
    (H : Capacity F c w u N a B)
    (hn : W^42 ≤ N)

namespace Marked
open GI.Faithful.Linked.Input
variable (D : t.Marked l a B) (hw : t.width ≤ W) (hl : k*(l+1) ≤ W)
    [DecidableEq G] (i v : Fin k) (fee : ℕ) (f : Inputs F c w u)

def solve := Gather.solve P H hn D.fit hw (fun i v => cell P H hn D hw hl i v fee) fee

theorem solve_short : Tables.Compact m ((solve P H hn D hw hl fee).run f) :=
  Gather.short P H hn D.fit hw _ fee f

theorem solve_exact (hi : t.S.Independent) (ok : Checks f (solve P H hn D hw hl fee)) :
    values ((solve P H hn D hw hl fee).run f) = t.solutions :=
  Gather.correct P H hn D.fit hw (fun i v => cell P H hn D hw hl i v fee) fee f hi
    (fun i v hv => ⟨correct P H hn D hw hl i v fee f hv,short P H hn D hw hl i v fee f⟩) ok

private theorem slots {k l W x y : ℕ} (h : k*(l+1) ≤ W) (hx : x ≤ y) :
    k^2*(x+l*y)+y ≤ (W^2+1)*y := by
  rw [Nat.succ_mul]
  apply Nat.add_le_add_right
  apply le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hx _))
  rw [Nat.add_comm y,← Nat.succ_mul,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply le_trans _ (Nat.pow_le_pow_left h 2)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

theorem solve_priced :
    let L := solve P H hn D hw hl fee
    L.localCost f ≤ (W^2+1)*(fee+work) ∧ (L.requests f).length ≤ (W^2+1)*calls := by
  have h := Gather.priced P H hn D.fit hw (fun i v => cell P H hn D hw hl i v fee) fee f
    (fun i v => priced P H hn D hw hl i v fee f)
  refine ⟨h.1.trans (slots hl (Nat.le_add_right _ _)),h.2.trans ?_⟩
  simpa only [zero_add] using slots hl (Nat.zero_le calls)

end Marked
end GI.LogSquared.Wide.Focused
end
