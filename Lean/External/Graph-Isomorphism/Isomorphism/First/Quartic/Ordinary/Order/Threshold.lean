module

public import Isomorphism.First.Quartic.Ordinary.Order.Count
public import GIMachine.Quartic.Binary.Compare
public import GIMachine.Quartic.Binary.Increment

@[expose] public section

/-!
# Reading logarithms directly from binary order words

A shift multiplies the denominator by a power of two. Comparison
with that word tests one threshold, even when the quotient itself
has exponentially many elements.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Engine.Order

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.Quartic.Binary

variable {α : Type} {Γ : Context α} (v : α → Atom.View)
    (b s : ∀ a, List (v a).G)

theorem threshold (hn : Num Γ (fun a => (v a).n)) (h : ∀ a, listGroup (b a) ≤ listGroup (s a))
    (hb : Word Γ (fun a => code ((v a).D.order (b a))))
    (hs : Word Γ (fun a => code ((v a).D.order (s a)))) :
    Num Γ (fun a => Nat.clog 2 ((v a).D.order (s a) / (v a).D.order (b a))) :=
  count v b s hn h (GI.RAM.Quartic.Binary.le hs.lift (shift (Num.index Γ) hb.lift))

theorem scaled (h : ∀ a, listGroup (b a) ≤ listGroup (s a)) {c : α → ℕ}
    (hb : Word Γ (fun a => code (c a * (v a).D.order (b a))))
    (hs : Word Γ (fun a => code ((v a).D.order (s a)))) :
    Num Γ (fun a => Image.bit ((v a).D.order (s a) / (v a).D.order (b a) ≤ c a)) := by
  apply (GI.RAM.Quartic.Binary.le hs hb).congr
  intro a
  apply congrArg Image.bit
  apply propext
  conv_rhs =>
    rw [← mul_le_mul_iff_left₀ (order_positive (v a) (b a)),
      Nat.div_mul_cancel (order_dvd _ _ _ (h a))]

end GI.Quartic.Large.Linear.Engine.Order
