module

public import Isomorphism.First.Quartic.Ordinary.RowBall.Parts
public import GIMachine.Graph.Rooted.Formula.Iterate

@[expose] public section

/-!
# Breadth-first growth of the controlled rows

A round stores a single membership bit per row. In an expansion a row
enters the next set precisely when an adjacent row was present. The
bound on the stored word therefore stays equal to the number of rows.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image GI.Faithful GI.Faithful.Linked
open First.Quartic.LabelScheme (bit_exists bit_eq_num bit_forall)
open GI.Quartic.OrdinaryRAM.Regular.Rows

variable {α : Type} {Γ : Context α} {k l : α → ℕ}
    {Q : α → Type} [∀ b, Group (Q b)]
    {ρ : ∀ b, RightAction (Q b) (Fin (k b))}
    {A : ∀ b, Parts (ρ b) (Fin (l b))}

def flags {k : ℕ} (s : Finset (Fin k)) := List.ofFn fun i => decide (i ∈ s)

abbrev Flags (Γ : Context α) (s : ∀ b, Finset (Fin (k b))) := Word Γ (fun b => flags (s b))

namespace Flags

variable {s : ∀ b, Finset (Fin (k b))}

theorem make (hk : Num Γ k) (h : Num (Γ.bindFin k) (fun z => bit (z.2 ∈ s z.1))) :
    Flags Γ s :=
  letters (f := fun b i => decide (i ∈ s b)) hk (h.congr fun _ =>
    congrArg bit decide_eq_true_eq.symm)

theorem item (h : Flags Γ s) (j : ∀ b, Fin (k b)) (hj : Num Γ (fun b => (j b).val)) :
    Num Γ (fun b => bit (j b ∈ s b)) :=
  (letter (f := fun b i => decide (i ∈ s b)) h j hj).congr fun _ =>
    congrArg bit decide_eq_true_eq

theorem liftFin (h : Flags Γ s) (n : α → ℕ) :
    Flags (Γ.bindFin n) (fun z => s z.1) := Word.liftFin h n

end Flags

namespace Regions

variable (h : Regions Γ A)
include h

theorem expandAt (s : ∀ b, Finset (Fin (k b))) (hs : Flags Γ s)
    (j : ∀ b, Fin (k b)) (hj : Num Γ (fun b => (j b).val)) :
    Num Γ (fun b => bit (j b ∈ (A b).expand (s b))) := by
  have ht := Num.finIndex Γ k
  have hin := (Flags.liftFin hs k).item Sigma.snd ht
  have hadj := (h.liftFin k).adjacent (fun z => j z.1) Sigma.snd (hj.liftFin k) ht
  exact (bit_exists (q := fun b i => i ∈ s b ∧ (A b).adjacent (j b) i)
    h.rows (bit_and hin hadj)).congr fun b => congrArg bit (propext ((A b).mem_expand _ _).symm)

theorem expand (s : ∀ b, Finset (Fin (k b))) (hs : Flags Γ s) :
    Flags Γ (fun b => (A b).expand (s b)) := by
  apply Flags.make h.rows
  exact (h.liftFin k).expandAt (fun z => s z.1) (Flags.liftFin hs k) Sigma.snd (Num.finIndex Γ k)

theorem ball (i : ∀ b, Fin (k b)) (hi : Num Γ (fun b => (i b).val))
    {u : α → ℕ} (hu : Num Γ u) :
    Flags Γ (fun b => (A b).ball (i b) (u b)) := by
  let v := fun b j => flags ((A b).ball (i b) j)
  have init : Flags Γ (fun b => (A b).ball (i b) 0) := by
    apply Flags.make h.rows
    apply (sameIndex (Num.finIndex Γ k) (hi.liftFin k)).congr
    intro z
    simp only [Parts.ball,Finset.mem_singleton]
  apply Word.iterate (v := v) init hu _ h.rows
  · intro b j _
    simp only [v,flags,List.length_ofFn,le_refl]
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have state : Flags Δ (fun z => (A z.1).ball (i z.1) z.2) := Word.input Δ none
  exact (h.pull (Δ := Δ) Prod.fst some (fun _ _ => rfl)).expand _ state

theorem touch (s : ∀ b, Finset (Fin (k b))) (hs : Flags Γ s)
    (p : ∀ b, Fin (l b)) (hp : Num Γ (fun b => (p b).val)) :
    Num Γ (fun b => bit (p b ∈ (A b).touch (s b))) := by
  have ht := Num.finIndex Γ k
  have hit := (h.liftFin k).meets (fun z => p z.1) Sigma.snd (hp.liftFin k) ht
  exact (bit_exists (q := fun b i => i ∈ s b ∧ (A b).meets (p b) i)
    h.rows (bit_and ((Flags.liftFin hs k).item Sigma.snd ht) hit)).congr fun b =>
      congrArg bit (propext ((A b).mem_touch _ _).symm)

theorem owner (s : ∀ b, Finset (Fin (k b))) (hs : Flags Γ s)
    (j : ∀ b, Fin (k b)) (hj : Num Γ (fun b => (j b).val)) :
    Num Γ (fun b => ((A b).owner (s b) (j b)).val) := by
  have hl := chooseNum h.left j hj
  have test := h.touch s hs (fun b => (A b).left (j b)) hl
  apply (test.iteEq (Num.const _ 1) (chooseNum h.right j hj) hl).congr
  intro b
  simp only [Parts.owner,bit_eq]
  split <;> rfl

end Regions
end GI.RAM.Quartic.Focus

