module

public import Isomorphism.LogSquared.ModelRAM.Digits

@[expose] public section

/-! # Access to an ordered product with a variable number of factors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Classical.Twist.Data (tuples tuples_size)

variable {b a k j : α → ℕ}

theorem digit_num (hb : Num Γ b) (ha : Num Γ a)
    (hp : Num Γ (fun i => b i ^ a i)) (h : ∀ i, 0 < b i)
    (hk : Num Γ k) (hj : Num Γ j) :
    Num Γ (fun i => digit (b i) (a i) (k i) (j i)) := by
  have powSub {r : α → ℕ} (hr : Num Γ r) :
      Num Γ (fun i => b i ^ (a i - r i)) :=
    Radix.bounded hp (Binary.pow (Binary.ofNum hb) (ha.sub hr))
      (fun i => Nat.pow_le_pow_right (h i) (Nat.sub_le _ _))
  exact First.Atom.Prime.divide (Radix.mod hk (powSub hj)) (powSub (hj.add (Num.const Γ 1)))

variable {X : α → Type} {l : ∀ i, List (X i)} {f : ∀ i, X i → Bits}

theorem tuple_entry (w : Archive.Visible Γ f l) (ha : Num Γ a)
    (hp : Num Γ (fun i => (l i).length ^ a i)) (h : ∀ i, 0 < (l i).length)
    (r : ∀ i, Fin (tuples (l i) (a i)).length) (hr : Num Γ (fun i => (r i).val))
    (s : ∀ i, Fin (a i)) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => f i ((tuples (l i) (a i)).get (r i) (s i))) := by
  choose z hz e using fun i => coordinate (l i) (a i) (r i) (s i)
  exact (w.get z ((digit_num w.count ha hp h hr hs).congr
    fun i => (hz i).symm)).congr (fun i => congrArg (f i) (e i))

end GI.LogSquared.Wide.Wire.ModelPlay
end
