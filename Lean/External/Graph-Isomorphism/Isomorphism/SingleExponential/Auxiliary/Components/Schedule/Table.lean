module

public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.Board
public import Isomorphism.SingleExponential.Auxiliary.Components.Schedule.Handle
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Movement

@[expose] public section

/-!
# Displaying a translated table from a batch archive

A single table access computes the same row-major index used during
the issue pass. The answer is shifted exactly once by the prescribed
representative, and in its original permutation numbering.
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

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, DecidableEq (G i)] {m : α → ℕ} {c : ℕ}
    {b : ∀ i, Board (q i)}

structure Visible (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (b : ∀ i, Board (q i)) : Prop where
  action : CoverRAM.Action Γ (fun i => (q i).u) (fun i => (b i).action)
  cell : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j k : ∀ i, (b (e i)).Index,
      Num Δ (fun i => (j i).val) → Num Δ (fun i => (k i).val) →
      Scan.Table Δ (fun i => (q (e i)).u ((b (e i)).offset (j i) (k i))) ∧
      Read Δ (fun i => ((b (e i)).datum (j i) (k i)).entry
        (q (e i)).D (q (e i)).π (q (e i)).inj)

namespace Visible

variable (v : Visible Γ q b)
include v

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Visible Δ (fun i => q (e i)) (fun i => b (e i)) where
  action := v.action.weaken f
  cell g := v.cell (e := e ∘ _) ⟨g.port ∘ f.port,fun j i =>
    (g.value (f.port j) i).trans (f.value j _)⟩

theorem reindex (e : β → α) : Visible (Γ.reindex e) (fun i => q (e i)) (fun i => b (e i)) :=
  v.weaken ⟨id,fun _ _ => rfl⟩

variable (h : ∀ i, (b i).Price (m i)) (hc : 2 ≤ c)

theorem inputs : Schedule.Inputs Γ q (fun i => (b i).schedule (h i) hc) := by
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
    (log : Schedule.Returned Γ q (fun i => (b i).schedule (h i) hc) r)
include hs hb hg log

theorem problem : SmallTable.Visible Γ (fun i => (b i).problem (r i)) := by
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

theorem finish (S : SmallTable.Solver) :
    Word Γ (fun i => Solvable.reply (q i).u ((b i).finish S (r i)).answer) :=
  S.physical (v.problem h hc hs hb hg log)

end Visible

end Board

end GI.RAM.Auxiliary.SingleExponential.Components
