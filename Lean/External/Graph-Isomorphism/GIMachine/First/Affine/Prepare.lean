module

public import GIMachine.First.Affine.Located
public import GIMachine.First.Wreath.View

@[expose] public section

/-!
# From the radical profile to the complete preparation

The lower interval lies entirely inside a group of order at most
the fourteenth power of the action degree. The refinement computation
is therefore used only on short sections. Its output is the ordered
sequence of upper endpoint lists.
-/

namespace GI.RAM.First.Affine

open GI.Tables GI.Tables.Fixed Formula

structure RefinementComputer : Prop where
  ordered : ∀ {α : Type} {Γ : Context α} {d : α → ℕ}
      (x : ∀ i, ImageTask (d i) 10) (r t : α → Rates) (U : ∀ i, Node (x i))
      (lt : ∀ i, (Node.bot (x i)).group < (U i).group),
    (∀ i, Nat.card (U i).group ≤ (x i).b^14) →
    Image.Data Γ x → Image.Given Γ x U →
      Word Γ (fun i => series
        (((AtomSearch.search (r i) (d i) 10).splitter (t i)).refineBelow (x i)
          (Node.bot (x i)) (U i) (lt i)).1)

variable {α : Type} {Γ : Context α} {a : ℕ} {d : α → ℕ}
    (x : ∀ i, ImageTask (d i) 10)

theorem base_given (z : ∀ i, Radical.State (x i) a)
    (hn : Num Γ (fun i => (x i).b))
    (h : Word Γ (fun i => profile (z i))) :
    Image.Given Γ x (fun i => (z i).base) := by
  have tail := h.afterFields (((hn.add (Num.const _ 1)).mul h.headField).add (Num.const _ 1))
  apply (Restrict.before_word h tail).congr
  intro i
  simp only [profile, node, Blocks.after_list, Restrict.before_append]
  rfl

variable (r : Rates) (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (hd : ∀ i, 5 ≤ d i) (F : ∀ i, Tables.Fixed.First (x i))
    (ha : ∀ i, IsMulCommutative (F i).U)

def prepared {d : ℕ} (hd : 5 ≤ d) (x : ImageTask d 10) (F : Tables.Fixed.First x)
    (ha : IsMulCommutative F.U) := (Prefix.engine r hd (aut d hd)).build x F ha

include ha in
theorem prepared_word (R : RadicalComputer r aut) (L : RefinementComputer) (h : Data Γ x) :
    Word Γ (fun i => description (prepared r aut (hd i) (x i) (F i) (ha i))) := by
  let z := fun i => result r aut (hd i) (x i)
  have pr := R.run hd x h
  have base := base_given x (fun i => (z i).toState) h.size pr
  have parts := L.ordered x (fun _ => Prefix.jointRates r a)
    (fun _ => Prefix.splitRates r a) (fun i => (z i).base)
    (fun i => Prefix.strict_bot (z i) (F i) (ha i))
    (fun i => (z i).toState.small (F i) (ha i)) h.toData base
  exact h.size.put.append (parts.append pr)

end GI.RAM.First.Affine

