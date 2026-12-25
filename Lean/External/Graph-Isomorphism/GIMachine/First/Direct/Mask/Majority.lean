module

public import GIMachine.First.Image.Locate
public import GIMachine.Graph.Rooted.Formula.Substitution
public import GITheory.Table.Label.Marks

@[expose] public section

/-!
# Computing the canonical active letters by two majority tests

For a fixed letter, count successful anchors separately for each
candidate partner. The first comparison is strict. In the second test
equality at the three-quarter threshold keeps the letter active.
-/

noncomputable section

namespace GI.RAM.First.Direct.Mask

open Formula Image
open GI.Simple.Support GI.Tables.Label GI.Tables.Label.Decode

variable {α : Type} {Γ : Context α} {v : α → ℕ}

theorem card {p : ∀ a, Fin (v a) → Prop} [∀ a, DecidablePred (p a)] (hv : Num Γ v)
    (h : Num (Γ.bindFin v) (fun z => bit (p z.1 z.2))) :
    Num Γ (fun a => (Finset.univ.filter (p a)).card) := by
  apply (Num.sumFin hv (f := fun a j => bit (p a j)) h).congr
  intro a
  have eq (j : Fin (v a)) : bit (p a j) = if p a j then 1 else 0 := by simp [bit]
  simp only [eq, Finset.sum_boole, Nat.cast_id]

theorem bits {p : ∀ a, Fin (v a) → Prop} [∀ a, DecidablePred (p a)] (hv : Num Γ v)
    (h : Num (Γ.bindFin v) (fun z => bit (p z.1 z.2))) :
    Word Γ (fun a => List.ofFn fun j => decide (p a j)) := by
  have out := Word.iteEq h (Num.const _ 1) (Word.bit _ true) (Word.bit _ false)
  apply (Word.tabulateFin hv (f := fun a j => [decide (p a j)])
    (out.congr (fun z => by by_cases he : p z.1 z.2 <;> simp [bit_eq, he]))).congr
  intro a
  change (List.ofFn ((fun x => [x]) ∘ fun j => decide (p a j))).flatten = _
  rw [← List.map_ofFn]
  generalize List.ofFn (fun j => decide (p a j)) = xs
  induction xs <;> simp_all only [List.map_nil, List.flatten_nil, List.map_cons,
    List.flatten_cons, List.singleton_append]

variable (V : ∀ a, Subgroup (Alt (v a))) [∀ a, DecidablePred (· ∈ V a)]

theorem pair (x y : ∀ a, Fin (v a)) (hv : Num Γ v)
    (h : Num (Γ.bindFin v) (fun z => bit (triple (V z.1) (x z.1) (y z.1) z.2))) :
    Num Γ (fun a => bit (paired (V a) (x a) (y a))) := by
  have len := card (p := fun a j => triple (V a) (x a) (y a) j) hv h
  apply (hv.iteLt ((Num.const _ 2).mul len) (Num.const _ 1) (Num.const _ 0)).congr
  intro a
  simp [paired, anchors, bit]

theorem test (x : ∀ a, Fin (v a)) (hv : Num Γ v)
    (h : Num ((Γ.bindFin v).bindFin fun z => v z.1)
      (fun z => bit (triple (V z.1.1) z.1.2 (x z.1.1) z.2))) :
    Num Γ (fun a => bit (x a ∈ active (V a))) := by
  have pass := pair (Γ := Γ.bindFin v) (v := fun z => v z.1)
    (fun z => V z.1) Sigma.snd (fun z => x z.1) (hv.liftFin v) h
  have len := card (p := fun a j => paired (V a) j (x a)) hv pass
  apply (((Num.const _ 4).mul len).iteLe ((Num.const _ 3).mul hv)
    (Num.const _ 1) (Num.const _ 0)).congr
  intro a
  simp [bit, active, partners]

theorem letters (hv : Num Γ v)
    (h : Num (((Γ.bindFin v).bindFin fun z => v z.1).bindFin fun z => v z.1.1)
      (fun z => bit (triple (V z.1.1.1) z.1.2 z.1.1.2 z.2))) :
    Word Γ (fun a => List.ofFn fun j => decide (j ∈ active (V a))) :=
  bits (p := fun a j => j ∈ active (V a)) hv
    (test (Γ := Γ.bindFin v) (v := fun z => v z.1)
      (fun z => V z.1) Sigma.snd (hv.liftFin v) h)

end GI.RAM.First.Direct.Mask
