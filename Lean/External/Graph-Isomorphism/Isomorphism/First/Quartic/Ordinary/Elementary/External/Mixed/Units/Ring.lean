module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Input
public import GIMachine.Quartic.Affine.Nonunit.Find
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# Ordered coordinates for the semisimple cut loop

A quotient need not be given in a basis. Its generators can repeat
or vanish, and all coordinate tests on their normal representatives
are retained. Multiplication must remain available when extra loop
registers or an index are adjoined.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

structure Stage where
  p : ℕ
  [prime : Fact p.Prime]
  B : Type
  [ring : Ring B]
  [alg : Algebra (ZMod p) B]
  [eq : DecidableEq B]
  c : Coordinates (ZMod p) B

namespace Stage

attribute [instance] prime ring alg eq

variable (s : Stage)

abbrev row (x : s.B) := Elimination.row s.c.tests x
abbrev rows (v : List s.B) := Elimination.rows s.c.tests v
abbrev answer (z : Option s.B) := Elimination.result s.c.tests z

end Stage

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {s : α → Stage}

structure Ready (Γ : Formula.Context α) (s : α → Stage) : Prop where
  prime : Num Γ (fun i => (s i).p)
  width : Num Γ (fun i => (s i).c.tests.length)
  gens : Word Γ (fun i => (s i).rows (s i).c.gens)
  product : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x y : ∀ i, (s (e i)).B,
      Word Δ (fun i => (s (e i)).row (x i)) →
      Word Δ (fun i => (s (e i)).row (y i)) →
      Word Δ (fun i => (s (e i)).row (x i * y i))

namespace Ready

variable (h : Ready Γ s)
include h

theorem weaken {e : β → α} (inc : Inclusion Γ Δ e) : Ready Δ (fun z => s (e z)) :=
  ⟨h.prime.weaken inc,h.width.weaken inc,h.gens.weaken inc,fun {_ _ f} k =>
    h.product (e := e ∘ f) ⟨k.port ∘ inc.port,
      fun i z => (k.value (inc.port i) z).trans (inc.value i (f z))⟩⟩

theorem reindex (e : β → α) : Ready (Γ.reindex e) (fun z => s (e z)) :=
  h.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem liftFin (k : α → ℕ) : Ready (Γ.bindFin k) (fun z => s z.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem count : Num Γ (fun i => (s i).c.gens.length) := Elimination.count h.gens

theorem zero : Word Γ (fun i => (s i).row 0) :=
  Elimination.zero_row _ h.width

theorem mul (x y : ∀ i, (s i).B)
    (hx : Word Γ (fun i => (s i).row (x i))) (hy : Word Γ (fun i => (s i).row (y i))) :
    Word Γ (fun i => (s i).row (x i * y i)) :=
  h.product (e := id) ⟨id,fun _ _ => rfl⟩ x y hx hy

theorem sub (x y : ∀ i, (s i).B)
    (hx : Word Γ (fun i => (s i).row (x i))) (hy : Word Γ (fun i => (s i).row (y i))) :
    Word Γ (fun i => (s i).row (x i - y i)) :=
  Elimination.sub_row (x := x) (y := y) h.prime hx hy

theorem add (x y : ∀ i, (s i).B)
    (hx : Word Γ (fun i => (s i).row (x i))) (hy : Word Γ (fun i => (s i).row (y i))) :
    Word Γ (fun i => (s i).row (x i + y i)) := by
  have hn := h.sub (fun _ => 0) y h.zero hy
  apply (h.sub x _ hx hn).congr
  intro i
  rw [zero_sub,sub_neg_eq_add]

theorem sandwich (x y : ∀ i, (s i).B)
    (hx : Word Γ (fun i => (s i).row (x i))) (hy : Word Γ (fun i => (s i).row (y i))) :
    Word Γ (fun i => (s i).rows ((s i).c.gens.map fun w => x i * w * y i)) := by
  let k := fun i => (s i).c.gens.length
  let l := fun z : Σ i, Fin (k i) => x z.1
  let w := fun z : Σ i, Fin (k i) => (s z.1).c.gens.get z.2
  have r := h.liftFin k
  have hw := Elimination.all_rows h.width h.gens
  have u := r.mul l w (hx.liftFin k) hw
  exact Elimination.map_rows (cs := fun i => (s i).c.tests) (l := fun i => (s i).c.gens)
    (fun i v => x i * v * y i) h.count
    (r.mul (fun z => l z * w z) (fun z => y z.1) u (hy.liftFin k))

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
