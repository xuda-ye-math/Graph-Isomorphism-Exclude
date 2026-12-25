module

public import GIE.Arrays.Grid

@[expose] public section

/-! # Indices and masks -/

noncomputable section
namespace GIE.Arrays

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

def mask {r : ℕ} (a : Fin r → Prop) := code (fun i => binary (a i))

def Mask (Γ : Context α) {n : α → ℕ} (a : ∀ i, Fin (n i) → Prop) :=
  View Γ (fun i j => binary (a i j))

namespace Mask

variable {a : ∀ i, Fin (n i) → Prop}

theorem lift (h : Mask Γ a) (d : α → ℕ) :
    Mask (Γ.bindFin d) (fun z => a z.1) := View.lift h d

theorem adjoin (h : Mask Γ a) (x : α → Bits) : Mask (Γ.adjoin x) a :=
  View.adjoin h x

theorem get (h : Mask Γ a) {x : ∀ i, Fin (n i)} (hx : Num Γ (fun i => (x i).val)) :
    Truth Γ (fun i => a i (x i)) := Truth.read (View.get h (j := x) hx)

theorem make (hn : Num Γ n) (h : Truth (Γ.bindFin n) (fun z => a z.1 z.2)) :
    Mask Γ a := View.make hn h.write

theorem size {r : ℕ} (x : Fin r → Prop) :
    (mask x).length ≤ extent r 2 := Arrays.size fun _ => binary_size _

theorem count (h : Mask Γ a) : Num Γ (fun i => Closure.amount (a i)) :=
  Truth.count (View.order h) ((h.lift n).get (x := Sigma.snd) (Num.finIndex Γ n))

end Mask

abbrev Pos {α : Type} (n : α → ℕ) := Σ i, Fin (n i)
abbrev next {α : Type} (n : α → ℕ) : Pos n → ℕ := fun z => n z.1
abbrev Context2 (Γ : Context α) (n : α → ℕ) := (Γ.bindFin n).bindFin (next n)

theorem ix (Γ : Context α) (n : α → ℕ) : Num (Context2 Γ n) (fun z => z.1.2.val) :=
  (Num.finIndex Γ n).liftFin (next n)

theorem iy (Γ : Context α) (n : α → ℕ) : Num (Context2 Γ n) (fun z => z.2.val) :=
  Num.finIndex (Γ.bindFin n) (next n)

theorem Truth.all₂ {P : ∀ i, Fin (n i) → Fin (n i) → Prop}
    (hn : Num Γ n) (h : Truth (Context2 Γ n) (fun z => P z.1.1 z.1.2 z.2)) :
    Truth Γ (fun i => ∀ a b, P i a b) :=
  Truth.all hn (F := fun i a => ∀ b, P i a b)
    (Truth.all (hn.liftFin n) (F := fun z : Pos n => P z.1 z.2) h)

end GIE.Arrays
