module

public import GIMachine.Quartic.Solvable.Inspect.Visible

@[expose] public section

/-!
# A bounded reverse pass over a coordinate list

The state after j steps is the result on the last j inputs. The body sees
only the next index and the encoded state, which is bounded by the supplied
number of rows. Both splitting and duplicate removal use this order.
-/

namespace GI.RAM.Quartic.Inspect

open Formula GI.FiniteAlgebra Elimination

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {I : α → Type} {b : α → ℕ}

theorem backward (a : ∀ i, Coordinates (ZMod (p i)) (V i)) (l : ∀ i, List (I i))
    (state : ∀ i, List (I i) → List (V i)) (hp : Num Γ p)
    (hw : Num Γ (fun i => (a i).tests.length)) (hl : Num Γ (fun i => (l i).length))
    (start : Word Γ (fun i => rows (a i).tests (state i [])))
    (bound : Num Γ b) (le : ∀ i j, (state i ((l i).drop j)).length ≤ b i)
    (step : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ j : ∀ z, Fin (l (e z)).length, Num Δ (fun z => (j z).val) →
      Word Δ (fun z => rows (a (e z)).tests (state (e z) ((l (e z)).drop ((j z).val+1)))) →
      Word Δ (fun z => rows (a (e z)).tests
        (state (e z) ((l (e z)).get (j z) :: (l (e z)).drop ((j z).val+1))))) :
    Word Γ (fun i => rows (a i).tests (state i (l i))) := by
  let n := fun i => (l i).length
  let v := fun i j => rows (a i).tests (state i ((l i).drop (n i - j)))
  let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  have init : Word Γ (fun i => v i 0) := start.congr (fun i => by simp only [v,n,Nat.sub_zero,
    List.drop_length])
  have next : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    let j : ∀ z : Σ i, Fin (n i), Fin (n z.1) :=
      fun z => ⟨n z.1 - (z.2.val+1),by have := z.2.isLt; omega⟩
    have hj : Num Δ (fun z => (j z).val) :=
      (hl.weaken inc).sub (((Num.finIndex Γ n).pull id some (fun _ _ => rfl)).add (Num.const _ 1))
    have prev : Word Δ (fun z => rows (a z.1).tests
        (state z.1 ((l z.1).drop ((j z).val+1)))) := by
      apply (Word.input Δ none).congr
      intro z
      change v z.1 z.2.val = _
      unfold v
      rw [show n z.1 - z.2.val = (j z).val + 1 from by
        have := z.2.isLt; dsimp only [j]; omega]
    apply (step inc j hj prev).congr
    intro z
    dsimp only [v]
    rw [List.drop_eq_getElem_cons (show n z.1 - (z.2.val+1) < (l z.1).length from (j z).isLt)]
    rfl
  have run := Word.iterateFin (v := v) init hl next (capacity_num hp bound hw) (by
    intro i j _
    exact (rows_length (a i).tests _).trans (Nat.add_le_add
      (Nat.add_le_add_right (le i _) _) (Nat.mul_le_mul_right _ (le i _))))
  exact run.congr fun i => by simp only [v,n,Nat.sub_self,List.drop_zero]

end GI.RAM.Quartic.Inspect
