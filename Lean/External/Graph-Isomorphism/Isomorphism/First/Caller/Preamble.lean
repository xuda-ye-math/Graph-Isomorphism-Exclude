module

public import Isomorphism.First.Caller.Residual

@[expose] public section

/-!
# Linking the verified graph preamble to a residual table block

The added block has an empty trace. Its cost depends only on the length
of the graph packet and is absorbed into the caller's local estimate.
-/

noncomputable section

namespace GI.Graph.FirstPlans

open GI.RAM GI.Tables

theorem combine_local {n m d u v A B a b : ℕ}
    (hu : u ≤ A*(n+2)^a) (hv : v ≤ B*(n+2+d+m)^b) :
    1+u+v ≤ (1+A+B)*(n+2+d+m)^max a b := by
  have hp : 0 < n+2+d+m := by omega
  have ha := hu.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left
    (by omega : n+2 ≤ n+2+d+m) a).trans (Nat.pow_le_pow_right hp (le_max_left a b))))
  have hb := hv.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (le_max_right a b)))
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ hp) ha) hb

namespace TableCaller

variable {ctx inner : Interface} {r : Rates} {T : ∀ d, 5 ≤ d → Reduction r d}

def prepend (B : Bank ctx) (c : TableCaller ctx inner T) : Caller ctx inner T where
  code := .seq (.basic (First.preamble ctx.slot B.start)) c.code
  A := 1+First.coefficient B.start+c.A
  k := max 482 c.k
  run := by
    intro d hd w h hf g hg
    obtain ⟨xs,hx,rest⟩ := c.run d hd w h hf g hg
    refine ⟨xs,hx,?_⟩
    intro s hs hw
    obtain ⟨a,ha,ta⟩ := First.preamble_run ctx.slot B.start B.slot w h hf s hw (B.empty hs)
    obtain ⟨b,hb,tb⟩ := rest s hs hw
    exact ⟨1+a+b,(Block.Eval.basic ha).seq hb,combine_local ta tb⟩

theorem linked_code (B : Bank ctx) (c : TableCaller ctx inner T) (p : Program) :
    (prepend B c).code.link p =
      .seq (First.preamble ctx.slot B.start) (c.code.link p) := rfl

theorem price (B : Bank ctx) (c : TableCaller ctx inner T) :
    (prepend B c).A = 1+First.coefficient B.start+c.A ∧
    (prepend B c).k = max 482 c.k := ⟨rfl,rfl⟩

end TableCaller
end GI.Graph.FirstPlans
