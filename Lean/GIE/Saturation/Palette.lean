module

public import GIE.Saturation.Class
public import GIE.Closure.Compute

@[expose] public section

/-! # Polynomial-size storage for integer colors and all singleton closures -/

noncomputable section
namespace GIE.Saturation

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Boundary
open GIE.Pieces

variable {A : ∀ i, Cut (n i)} {c : ∀ i, Palette (n i)} {x y : ∀ i, Fin (n i)}

def table {v} (c : Palette v) := grid fun x y => Codec.nat.put (c x y)

theorem table_bound {v} {c : Palette v} (h : bounded c) :
    (table c).length ≤ extent v (extent v (width v)) :=
  Grid.bound (x := fun x y => Codec.nat.put (c x y)) fun x y => by
    rw [Codec.nat_length]
    exact h x y

theorem width_num (hn : Num Γ n) : Num Γ (fun i => width (n i)) :=
  (hn.mul hn).add (.const _ 1)

theorem span_num (hn : Num Γ n) : Num Γ (fun i => span (n i)) :=
  (Num.const _ 9).add ((width_num hn).mul (width_num hn))

def Look (Γ : Context α) {n : α → ℕ} (c : ∀ i, Palette (n i)) :=
  Grid Γ (fun i x y => Codec.nat.put (c i x y))

namespace Look

theorem lift (h : Look Γ c) (m : α → ℕ) :
    Look (Γ.bindFin m) (fun z => c z.1) := Grid.lift h m

theorem get (h : Look Γ c) (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) : Num Γ (fun i => c i (x i) (y i)) :=
  (Grid.get h (x := x) (y := y) hx hy).headField.congr fun i =>
    by simpa using field_zero (c i (x i) (y i)) []

theorem make (hn : Num Γ n)
    (h : Num (Context2 Γ n) (fun z => c z.1.1 z.1.2 z.2)) : Look Γ c :=
  Grid.make hn hn h.put

end Look

def colors (z : Prop × Prop × ℕ) :=
  pair (binary z.1) (pair (binary z.2.1) (Codec.nat.put z.2.2))

theorem injective : Function.Injective colors := by
  rintro ⟨a,c,d⟩ ⟨e,f,g⟩ h
  simp only [colors,pair_equal,binary_injective.eq_iff,Codec.nat.injective.eq_iff] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  rfl

theorem palette (a : Cut.Known Γ A) (h : Look Γ c) :
    View Γ (fun i x => colors (group (A i) (c i) x)) := by
  apply View.make a.order
  have f := Num.finIndex Γ n
  exact writePair ((a.core.lift n).get (x := Sigma.snd) f).write (writePair
    ((a.rest.lift n).get (x := Sigma.snd) f).write
    ((h.lift n).get (n := Arrays.next n) (x := Sigma.snd) (y := Sigma.snd) f f).put)

theorem reach_board (a : Cut.Known Γ A) (h : Look Γ c) (ht : Num Γ t) :
    Board Γ (fun i => reach (A i) (t i) (c i)) := by
  have e (i : α) (x) := recode (group (A i) (c i)) (c i) (t i) (fun y => y = x)
    injective Codec.nat.injective
  have q (i : α) : reach (A i) (t i) (c i) = fun x => cl (fun y => colors (group (A i) (c i) y))
      (fun y z => Codec.nat.put (c i y z)) (t i) (fun y => y = x) := funext (e i)
  simp only [q]
  apply View.make (a := fun i x => mask (cl (fun y => colors (group (A i) (c i) y))
    (fun y z => Codec.nat.put (c i y z)) (t i) (fun y => y = x))) a.order
  exact compute (a.order.liftFin n) (ht.liftFin n) ((palette a h).lift n) (Grid.lift h n)
    (Mask.make (a.order.liftFin n) (Truth.same (n := Arrays.next (Arrays.next n)) (x := Sigma.snd)
      (y := fun z => z.1.2) (iy Γ n) (ix Γ n)))

end GIE.Saturation
