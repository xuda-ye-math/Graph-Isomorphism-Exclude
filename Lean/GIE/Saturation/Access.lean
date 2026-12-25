module

public import GIE.Saturation.Palette

@[expose] public section

/-! # Computing one coordinate of a pair signature -/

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

theorem frequency {r s : α → ℕ} (hn : Num Γ n) (h : Look Γ c)
    (hx : Num Γ (fun i => (x i).val)) (hy : Num Γ (fun i => (y i).val))
    (hr : Num Γ r) (hs : Num Γ s) :
    Num Γ (fun i => freq (c i) (x i) (y i) (r i) (s i)) := by
  apply Truth.count hn (F := fun i z => c i (x i) z = r i ∧ c i z (y i) = s i)
  have f := Num.finIndex Γ n
  have a := (h.lift n).get (n := Arrays.next n) (x := fun z => x z.1) (y := Sigma.snd)
    (hx.liftFin n) f
  have d := (h.lift n).get (n := Arrays.next n) (x := Sigma.snd) (y := fun z => y z.1)
    f (hy.liftFin n)
  exact (Truth.num a (hr.liftFin n)).both (Truth.num d (hs.liftFin n))

structure Probe (Γ : Context α) {n : α → ℕ} (A : ∀ i, Cut (n i)) (t : α → ℕ)
    (c : ∀ i, Palette (n i)) (x y : ∀ i, Fin (n i)) : Prop where
  known : Cut.Known Γ A
  old : Look Γ c
  clos : Board Γ (fun i => reach (A i) (t i) (c i))
  left : Num Γ (fun i => (x i).val)
  right : Num Γ (fun i => (y i).val)

namespace Probe

theorem lift (h : Probe Γ A t c x y) (m : α → ℕ) : Probe (Γ.bindFin m)
    (fun z => A z.1) (fun z => t z.1) (fun z => c z.1) (fun z => x z.1) (fun z => y z.1) :=
  ⟨h.known.lift m,h.old.lift m,h.clos.lift m,h.left.liftFin m,h.right.liftFin m⟩

theorem read (h : Probe Γ A t c x y) (hj : Num Γ m) :
    Num Γ (fun i => key (A i) (t i) (c i) (x i) (y i) (m i)) := by
  have w := width_num h.known.order
  have s := hj.sub (.const _ 9)
  have f := frequency (x := x) (y := y) h.known.order h.old h.left h.right
    (Atom.Prime.divide s w) (Radix.mod s w)
  have x₁ := h.old.get (x := x) (y := y) h.left h.right
  have x₂ := h.old.get (x := y) (y := x) h.right h.left
  have x₃ := h.old.get (x := x) (y := x) h.left h.left
  have x₄ := h.old.get (x := y) (y := y) h.right h.right
  have x₅ := Truth.same (x := x) (y := y) h.left h.right
  have x₆ := h.known.edge.get (x := x) (y := y) h.left h.right
  have x₇ := h.known.core.get (x := x) h.left
  have x₈ := h.known.rest.get (x := x) h.left
  have x₉ := h.clos.get (x := x) (y := y) h.left h.right
  exact hj.iteEq (.const _ 0) x₁ (hj.iteEq (.const _ 1) x₂ (hj.iteEq (.const _ 2) x₃
    (hj.iteEq (.const _ 3) x₄ (hj.iteEq (.const _ 4) x₅ (hj.iteEq (.const _ 5) x₆
    (hj.iteEq (.const _ 6) x₇ (hj.iteEq (.const _ 7) x₈ (hj.iteEq (.const _ 8) x₉ f))))))))

end Probe

end GIE.Saturation
