module

public import Isomorphism.SingleExponential.Auxiliary.SmallTable.Replay

@[expose] public section

/-!
# Small faithful table solver

No auxiliary solver is needed. For zero letters we inspect the presence
bit of each diagonal cell. At positive degree the lifted table replay
executes every one-block intersection on the same faithful domain.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Tables
open GI.Tables.SingleExponential

namespace Visible

variable {α : Type} {Γ : Formula.Context α} {q : α → Problem} (h : Visible Γ q)

include h

theorem passes : Num Γ (fun i => bit (q i).passes) := by
  let n := fun i => (q i).t.rows
  let abs := fun i (j : (q i).Index) => (q i).t.cell j j = none
  have hj := Num.finIndex Γ n
  have hw := h.cells (Δ := Γ.bindFin n) (f := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    Sigma.snd Sigma.snd hj hj
  have test := Solvable.absent (fun z : Σ i, Fin (n i) => (q z.1).u)
    (fun z => (q z.1).t.cell z.2 z.2) hw
  apply (noneFin (p := abs) h.rows test).congr
  intro i
  apply congrArg bit
  exact propext (forall_congr' fun j => by
    change ¬(q i).t.cell j j = none ↔ ((q i).t.cell j j).isSome = true
    cases (q i).t.cell j j <;> simp)

theorem zero : Word Γ (fun i => Solvable.reply (q i).u (q i).zero) := by
  have unit : Word Γ (fun i => Solvable.reply (q i).u (some ⟨[],1⟩)) := by
    apply Solvable.assemble (fun i => (q i).u) (fun _ => some ⟨[],1⟩)
    · exact (Num.const _ 0).congr fun _ => (bit_false (Option.some_ne_none _)).symm
    · exact PermList.empty _
    · apply Word.congr (Scan.Table.identity h.degree)
      intro i
      change _ = (Codec.permutation _).put ((q i).u 1)
      rw [map_one]
  apply (Word.iteEq h.passes (Num.const _ 1) unit (Word.bit _ false)).congr
  intro i
  unfold Problem.zero
  by_cases hp : (q i).passes
  · rw [ite_eq_left (bit_true hp),ite_eq_left hp]
  rw [ite_eq_right (mt (bit_eq _).mp hp),ite_eq_right hp]
  rfl

theorem physical : Word Γ (fun i => Solvable.reply (q i).u (q i).solve) := by
  apply cases_word (bit_isZero h.degree)
  · let e := @Subtype.val α (fun i => (q i).s = 0)
    have h₀ := h.weaken (Δ := Γ.reindex e) (f := e) ⟨id,fun _ _ => rfl⟩
    apply h₀.zero.congr
    intro i
    rw [Problem.solve,dite_eq_left i.property]
    rfl
  · let e := @Subtype.val α (fun i => ¬(q i).s = 0)
    have h₁ := h.weaken (Δ := Γ.reindex e) (f := e) ⟨id,fun _ _ => rfl⟩
    apply (h₁.positive (fun i => Nat.pos_of_ne_zero i.property)).congr
    intro i
    rw [Problem.solve,dite_eq_right i.property]
    rfl

end Visible

def solver : Solver where
  run := Problem.solve
  good := Problem.good
  physical := fun h => h.physical

end GI.RAM.Auxiliary.SingleExponential.SmallTable
