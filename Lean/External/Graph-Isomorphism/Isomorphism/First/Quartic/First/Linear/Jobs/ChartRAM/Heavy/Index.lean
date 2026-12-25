module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Nodes
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Locating a heavy chief step by replay

After the end of the chief series replay stays at the last subgroup
and charges zero. A test that fails on these stationary zero steps
therefore sees exactly the same candidates in the bounded scan.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Service GI.Vector.Affine.Search GI.Abelian.Heavy

variable (v : Atom.View) (s : List v.G) (hs : listGroup s = ⊤) (A B : NodeAt v)

abbrev limit (v : Atom.View) := Fintype.card v.X ^ 2

def rowAt (j : ℕ) := (Enumerate.next v s hs)^[j] A

def eligible (j : Fin (limit v)) :=
  2 * Compute.total v.D s hs A < 3 * Weight.bill v s hs (rowAt v s hs A j.val)


theorem readings (k : ℕ) (ha : A.group ≤ B.group)
    (h : Nat.card v.G ≤ 2^k * Nat.card B.group)
    (P : NodeAt v → NodeAt v → ℕ → Prop) (hz : ∀ x, ¬ P x x 0) :
    (∃ r ∈ (Compute.Series.loop v.D s hs A k B ha h).rows,
      P r.lower r.upper (r.weight v.D)) ↔
    ∃ i : Fin k, P ((Enumerate.next v s hs)^[i.val] B)
      (Enumerate.next v s hs ((Enumerate.next v s hs)^[i.val] B))
      (Weight.bill v s hs ((Enumerate.next v s hs)^[i.val] B)) := by
  induction k generalizing B with
  | zero => rw [Compute.Series.loop]; simp [Compute.Series.finish]
  | succ k ih =>
    rw [Compute.Series.loop]
    dsimp only
    split
    next he =>
      have hn : Enumerate.next v s hs B = B := dite_eq_left he
      simp [Compute.Series.finish,Function.iterate_fixed hn,hn,Weight.bill,he,hz]
    next he =>
      have hn : Enumerate.next v s hs B =
          (B.oneStep v.D s hs (Enumerate.proper v s B he)).upper := dite_eq_right he
      rw [Fin.exists_fin_succ]
      simp only [Compute.Series.advance,List.mem_cons,or_and_right,exists_or,
        exists_eq_left,ih,Fin.val_zero,Fin.val_succ,Function.iterate_zero_apply,
        Function.iterate_succ_apply,hn]
      rw [Weight.bill,dite_eq_right he]
      rfl

theorem passing {x y : NodeAt v} :
    (∃ r ∈ (Compute.Series.build v.D s hs A).rows,
      2 * Compute.total v.D s hs A < 3 * r.weight v.D ∧ r.lower = x ∧ r.upper = y) ↔
    ∃ i : Fin (limit v), eligible v s hs A i ∧ rowAt v s hs A i.val = x ∧
      Enumerate.next v s hs (rowAt v s hs A i.val) = y := by
  unfold Compute.Series.build
  exact readings v s hs A A _ _ _
    (fun b u w => 2 * Compute.total v.D s hs A < 3 * w ∧ b = x ∧ u = y)
    (fun _ h => by have := h.1; omega)

theorem chosen {r : Compute.Row A} (hr : Compute.choose v.D s hs A = some r) :
    ∃ i : Fin (limit v), eligible v s hs A i := by
  have he := List.find?_some hr
  obtain ⟨i,hi,_⟩ := (passing v s hs A (x := r.lower) (y := r.upper)).mp
    ⟨r,List.mem_of_find?_eq_some hr,of_decide_eq_true he,rfl,rfl⟩
  exact ⟨i,hi⟩

theorem passed (i : Fin (limit v)) (hi : eligible v s hs A i) :
    ∃ r, Compute.choose v.D s hs A = some r ∧ rowAt v s hs A i.val = r.lower ∧
      Enumerate.next v s hs (rowAt v s hs A i.val) = r.upper := by
  obtain ⟨r,hr,he,hl,hu⟩ := (passing v s hs A (x := rowAt v s hs A i.val)
    (y := Enumerate.next v s hs (rowAt v s hs A i.val))).mpr ⟨i,hi,rfl,rfl⟩
  exact ⟨r,Compute.find_heavy _ hr he,hl.symm,hu.symm⟩

theorem no_choice :
    Compute.choose v.D s hs A = none ↔ ∀ i : Fin (limit v), ¬ eligible v s hs A i := by
  constructor
  · intro h i hi
    obtain ⟨r,hr,_⟩ := passed v s hs A i hi
    rw [h] at hr
    contradiction
  intro h
  cases hc : Compute.choose v.D s hs A with
  | none => rfl
  | some r =>
    obtain ⟨i,hi⟩ := chosen v s hs A hc
    exact (h i hi).elim

end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

