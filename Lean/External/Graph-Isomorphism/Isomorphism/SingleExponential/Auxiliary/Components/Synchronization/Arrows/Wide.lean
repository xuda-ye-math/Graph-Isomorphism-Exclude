module

public import Isomorphism.SingleExponential.Auxiliary.Components.Engine.Reduce

@[expose] public section

/-!
# A shifted board with an independent orbit parameter

At a failed large level the table has one row for each parent, while the requests are
charged through a smaller orbit parameter. The board, its cells, its replies and the solved
table are unchanged. Only the price of the batch is stated separately.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation

namespace Board

section Price

variable {p m c t : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]
    {q : Comparison p G X W} (b : Board q)

/-- The price of a board whose requests use the orbit parameter `t`. -/
structure Wide (t m c : ℕ) : Prop where
  ht : 2 ≤ t
  count : b.n * b.n ≤ t ^ c
  small : ∀ i j, t * (b.datum i j).B.dimension ^ 2 ≤ m ^ 2
  room : ∀ i j, (b.datum i j).B.ambient.1 ≤ m ^ 12

/-- The batch of all cells at the orbit parameter `t`. -/
def wide (h : b.Wide t m c) : Schedule p G m c where
  n := b.n * b.n
  t := t
  ht := h.ht
  count := h.count
  request k := b.datum (b.position k).1 (b.position k).2
  small _ := h.small _ _
  room _ := h.room _ _

/-- The ordinary price is the special case in which the orbit parameter is the row count. -/
theorem Price.wide {b : Board q} (h : b.Price m) (hc : 2 ≤ c) : b.Wide b.n m c :=
  ⟨h.ht, by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by have := h.ht; omega) hc, h.small, h.room⟩

end Price

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, DecidableEq (G i)] {m t : α → ℕ} {c : ℕ}
    {b : ∀ i, Board (q i)}

namespace Visible

variable (v : Visible Γ q b)
include v

variable (h : ∀ i, (b i).Wide (t i) (m i) c)

theorem wideInputs : Schedule.Inputs Γ q (fun i => (b i).wide (h i)) := by
  refine ⟨v.action.count.mul v.action.count,?_⟩
  intro β Δ e f j hj
  let n := v.action.count.weaken f
  have hd := Atom.Prime.divide hj n
  have hm := (hj.sub (n.mul hd)).congr fun i => Nat.mod_eq_sub_mul_div.symm
  exact (v.cell f (fun i => ((b (e i)).position (j i)).1)
    (fun i => ((b (e i)).position (j i)).2) hd hm).2

variable (hs : Num Γ (fun i => Fintype.card (X i)))
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hg : PermList Γ (fun i => (q i).gens.map (q i).u))
    {r : ∀ i, (b i).Raw}
    (log : Schedule.Returned Γ q (fun i => (b i).wide (h i)) r)
include hs hb hg log

theorem wideProblem : SmallTable.Visible Γ (fun i => (b i).problem (r i)) := by
  refine ⟨hs,hb,v.action.count,hg,v.action.list hs (fun i => (q i).gens) hg,?_⟩
  intro β Δ e f j k hj hk
  have index := hk.add ((v.action.count.weaken f).mul hj)
  have raw := log.get f (fun i => finProdFinEquiv (j i,k i)) index
  have out : Word Δ (fun i => Solvable.reply
      ((q (e i)).u.comp ((b (e i)).datum (j i) (k i)).K.subtype)
      ((b (e i)).atCell (r (e i)) (j i) (k i)).answer) := by
    apply raw.congr
    intro i
    let a := b (e i)
    let W := fun t (z : a.Packet t) => Solvable.reply
      ((q (e i)).u.comp (a.datum t.1 t.2).K.subtype) z.answer
    exact (Grid.output (A := a.Packet) (r (e i)) W (j i) (k i)).symm
  exact Solvable.shift (fun i => (q (e i)).u)
    (fun i => ((b (e i)).datum (j i) (k i)).K.subtype)
    (fun i => (b (e i)).offset (j i) (k i))
    (fun i => ((b (e i)).atCell (r (e i)) (j i) (k i)).answer)
    (hs.weaken f) (v.cell f j k hj hk).1 out

theorem wideFinish (S : SmallTable.Solver) :
    Word Γ (fun i => Solvable.reply (q i).u ((b i).finish S (r i)).answer) :=
  S.physical (v.wideProblem h hs hb hg log)

end Visible

end Board

open Ideals Aggregate Double.Site Double.Site.Prepared
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Part

variable {α : Type} {Γ : Context α} {w : α → Site} {c : ℕ} {f : entries.Steps c}
    {d : ∀ i, Displayed (w i).x}

/-- The physical batch of a board whose requests use an independent orbit parameter. -/
theorem wideBoarded (S : SmallTable.Solver) (v : Input f Γ w d)
    (a : ∀ i, Part (w i)) (b : ∀ i, Board (a i).q) (t : α → ℕ)
    (p : ∀ i, (b i).Wide (t i) (w i).j.dimension c)
    (u : Board.Visible Γ (fun i => (a i).q) b) (z : Presented Γ (fun i => (a i).q)) :
    Site.Handles f Γ w
      (fun i => ((b i).wide (p i)).task (a i) ((b i).finish S)) := by
  apply Schedule.handles a _ _ v (u.wideInputs p)
  intro β g r log
  exact (u.reindex g).wideFinish (fun i => p (g i)) (v.frame.degree.reindex g)
    (v.frame.budget.reindex g) (Word.reindex z.labels g) log S

end Part

end GI.RAM.Auxiliary.SingleExponential.Components
