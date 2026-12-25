module

public import GIMachine.Quartic.Solvable.Inspect.Cuts
public import GIMachine.Quartic.Elimination.Span
public import GIReduce.Algebra.Finite.ExtensionRows

@[expose] public section

/-!
# Testing suffix spans by rectangular prime-field elimination
-/

noncomputable section

namespace GI.RAM.Quartic.Elimination

open Formula First.Image GI.FiniteAlgebra
open scoped Classical

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {cs : ∀ i, List (V i →ₗ[ZMod (p i)] ZMod (p i))} {xs : ∀ i, List (V i)}

theorem drop_rows (hc : Num Γ (fun i => (cs i).length))
    (h : Word Γ (fun i => rows (cs i) (xs i))) {t : α → ℕ} (ht : Num Γ t) :
    Word Γ (fun i => rows (cs i) ((xs i).drop (t i))) := by
  let l := fun i => List.finRange ((xs i).drop (t i)).length
  let n := fun i => (l i).length
  have hn : Num Γ n := ((count h).sub ht).congr (fun i => by simp [n,l])
  let j := fun z : (i : α) × Fin (n i) => (l z.1).get z.2
  let u : ∀ z : (i : α) × Fin (n i), Fin (xs z.1).length :=
    fun z => ⟨t z.1 + (j z).val,by
      have hlt := (j z).isLt.trans_eq List.length_drop
      omega⟩
  have hu : Num (Γ.bindFin n) (fun z => (u z).val) :=
    ((ht.liftFin n).add (Num.finIndex Γ n)).congr fun z => by
      simp [u,j,l]
  have w := row_at (Γ := Γ.bindFin n) (p := fun z => p z.1) (V := fun z => V z.1)
    (cs := fun z => cs z.1) (xs := fun z => xs z.1) (i := u)
    (hc.liftFin n) (h.liftFin n) hu
  have wa : Word (Γ.bindFin n) (fun z =>
      row (cs z.1) (((xs z.1).drop (t z.1)).get (j z))) :=
    w.congr fun z => by simp only [List.get_eq_getElem,List.getElem_drop,u]
  apply (map_rows (l := l) (fun i => ((xs i).drop (t i)).get) hn wa).congr
  intro i
  unfold l
  rw [List.map_get_finRange]

theorem select_rows {K : α → Type} [∀ i, Field (K i)] [∀ i, Module (K i) (V i)]
    (hc : Num Γ (fun i => (cs i).length))
    (h : Word Γ (fun i => rows (cs i) (xs i)))
    (test : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ (j : ∀ z, Fin (xs (e z)).length), Num Δ (fun z => (j z).val) →
      Num Δ (fun z => bit ((xs (e z)).get (j z) ∈
        rowSpan (K (e z)) ((xs (e z)).drop ((j z).val+1))))) :
    Word Γ (fun i => rows (cs i) (ExtensionRows.select (K i) (xs i))) := by
  let l := fun i => List.finRange (xs i).length
  let n := fun i => (l i).length
  have hn : Num Γ n := (count h).congr (fun i => by simp [n,l])
  let j := fun z : (i : α) × Fin (n i) => (l z.1).get z.2
  have hj : Num (Γ.bindFin n) (fun z => (j z).val) :=
    (Num.finIndex Γ n).congr fun z => by simp [j,l]
  have hm := test (e := Sigma.fst) ⟨some, fun _ _ => rfl⟩ j hj
  have vr := row_at (Γ := Γ.bindFin n) (p := fun z => p z.1) (V := fun z => V z.1)
    (cs := fun z => cs z.1) (xs := fun z => xs z.1) (i := j)
    (hc.liftFin n) (h.liftFin n) hj
  have out := Word.iteEq hm (Num.const _ 1)
    (empty (p := fun z => p z.1) (V := fun z => V z.1) (fun z => cs z.1)) (singleton vr)
  apply Inspect.collect cs l (fun i => ExtensionRows.retain (K i) (xs i)) hn
  apply out.congr
  intro z
  change _ = rows _ (ExtensionRows.retain (K z.1) _ (j z))
  by_cases ht : (xs z.1).get (j z) ∈ rowSpan (K z.1) ((xs z.1).drop ((j z).val+1))
  · rw [bit_true ht,ExtensionRows.retain,ite_eq_left ht,ite_eq_left rfl]
  · rw [bit_false ht,ExtensionRows.retain,ite_eq_right ht,ite_eq_right Nat.zero_ne_one]

end GI.RAM.Quartic.Elimination
