module

public import Isomorphism.First.Quartic.Ordinary.RowRecover.Columns
public import GIMachine.First.Quartic.LabelScheme.Roster
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Bits on a single domain and on pairs

Incidence is stored in row order. A pair consists of a row index
and a point index. Its offset is the point index plus the number
of points times the row index.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image GI.Faithful GI.Faithful.Linked

variable {α : Type} {Γ : Context α} {d m s k n : α → ℕ}

theorem letter {f : ∀ a, Fin (n a) → Bool}
    (hw : Word Γ (fun a => List.ofFn (f a))) (i : ∀ a, Fin (n a))
    (hi : Num Γ (fun a => (i a).val)) : Num Γ (fun a => bit (f a (i a) = true)) := by
  apply (((hw.drop hi).iteTop (Word.bit Γ true) (Word.const Γ [])).length).congr
  intro a
  have he : (i a).val < (List.ofFn (f a)).length := by simp
  simp only [List.drop_eq_getElem_cons he,List.getElem_ofFn,List.headD_cons]
  cases f a (i a) <;> simp [bit]

theorem oneBit {f : α → Bool} (hf : Num Γ (fun a => bit (f a = true))) :
    Word Γ (fun a => [f a]) := by
  apply (Word.iteEq hf (Num.const Γ 1) (Word.bit Γ true) (Word.bit Γ false)).congr
  intro a
  cases f a <;> simp [bit]

theorem letters {f : ∀ a, Fin (n a) → Bool} (hn : Num Γ n)
    (hf : Num (Γ.bindFin n) (fun z => bit (f z.1 z.2 = true))) :
    Word Γ (fun a => List.ofFn (f a)) := by
  apply (Word.tabulateFin hn (f := fun a i => [f a i]) (oneBit hf)).congr
  intro a
  change (List.ofFn ((fun b => [b]) ∘ f a)).flatten = _
  rw [← List.map_ofFn]
  generalize List.ofFn (f a) = xs
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons,List.flatten_cons,ih,List.singleton_append]

theorem square {f : ∀ a, Fin (k a) → Fin (n a) → Bool} (hk : Num Γ k) (hn : Num Γ n)
    (hf : Num ((Γ.bindFin k).bindFin fun z => n z.1)
      (fun z => bit (f z.1.1 z.1.2 z.2 = true))) :
    Word Γ (fun a => (List.ofFn fun i => List.ofFn (f a i)).flatten) :=
  Word.tabulateFin hk (f := fun a i => List.ofFn (f a i))
    (letters (Γ := Γ.bindFin k) (f := fun z => f z.1 z.2) (hn.liftFin k) hf)

theorem flat {k n : ℕ} (f : Fin k → Fin n → Bool) :
    (List.ofFn fun i => List.ofFn (f i)).flatten =
      List.ofFn (fun x : Fin (k*n) => f (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2) := by
  rw [List.ofFn_mul]
  congr 2
  funext i
  congr 2
  funext j
  have h (hij : i.val*n+j.val < k*n) : (⟨i.val*n+j.val,hij⟩ : Fin (k*n)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    exact (congrArg (· + j.val) (Nat.mul_comm _ _)).trans (Nat.add_comm _ _)
  rw [h,Equiv.symm_apply_apply]

theorem Data.incidenceAt {G Q : α → Type} [∀ a, Group (G a)] [∀ a, Group (Q a)]
    {t : ∀ a, Input (d a) (m a) (s a) (k a) (n a) (G a) (Q a)}
    (h : Data Γ t) (i : ∀ a, Fin (k a)) (x : ∀ a, Fin (n a))
    (hi : Num Γ (fun a => (i a).val)) (hx : Num Γ (fun a => (x a).val)) :
    Num Γ (fun a => bit ((t a).incidence (i a) (x a) = true)) := by
  let f := fun a (z : Fin (k a*n a)) =>
    (t a).incidence (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
  have hw : Word Γ (fun a => List.ofFn (f a)) := h.incidence.congr fun _ => flat _
  apply (letter hw (fun a => finProdFinEquiv (i a,x a)) (hx.add (h.pointCount.mul hi))).congr
  intro a
  simp only [f,Equiv.symm_apply_apply]

end GI.RAM.Quartic.Focus

