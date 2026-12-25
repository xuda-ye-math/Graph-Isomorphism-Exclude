module

public import Isomorphism.First.Quartic.Ordinary.RowRecover.Incidence
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Address
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Factor
public import GIReduce.Bound.Ordinary.Enlarge.Focus.Stage

@[expose] public section

/-!
# Endpoints and adjacency in a linked comparison

An edge has two endpoints, both in a common numbered set of parts.
The adjacency test below also handles loops and parallel edges.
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

theorem chooseNum {f : (Σ b, Fin (k b)) → ℕ} (h : Num (Γ.bindFin k) f)
    (i : ∀ b, Fin (k b)) (hi : Num Γ (fun b => (i b).val)) :
    Num Γ (fun b => f ⟨b,i b⟩) :=
  RowMarks.select_word h.ones i hi

theorem anyBit {p q : α → Prop} (hp : Num Γ (fun b => bit (p b)))
    (hq : Num Γ (fun b => bit (q b))) : Num Γ (fun b => bit (p b ∨ q b)) := by
  apply (bit_not (bit_and (bit_not hp) (bit_not hq))).congr
  intro b
  exact congrArg bit (propext (by tauto))

theorem sameIndex {i j : ∀ b, Fin (k b)}
    (hi : Num Γ (fun b => (i b).val)) (hj : Num Γ (fun b => (j b).val)) :
    Num Γ (fun b => bit (i b = j b)) :=
  (bit_eq_num hi hj).congr fun _ => congrArg bit (propext Fin.val_inj)

structure Regions (Γ : Context α) (A : ∀ b, Parts (ρ b) (Fin (l b))) : Prop where
  rows : Num Γ k
  parts : Num Γ l
  left : Num (Γ.bindFin k) (fun z => ((A z.1).left z.2).val)
  right : Num (Γ.bindFin k) (fun z => ((A z.1).right z.2).val)

namespace Regions

variable (h : Regions Γ A)
include h

theorem pull {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j b, Δ.val (r j) b = Γ.val j (e b)) :
    Regions Δ (fun b => A (e b)) := by
  refine ⟨h.rows.pull e r he,h.parts.pull e r he,?_,?_⟩
  · apply h.left.pull (Δ := Δ.bindFin (fun b => k (e b))) (fun z => ⟨e z.1,z.2⟩) (Option.map r)
    rintro (_ | j) z
    · rfl
    exact he _ _
  apply h.right.pull (Δ := Δ.bindFin (fun b => k (e b))) (fun z => ⟨e z.1,z.2⟩) (Option.map r)
  rintro (_ | j) z
  · rfl
  exact he _ _

theorem liftFin (n : α → ℕ) : Regions (Γ.bindFin n) (fun z => A z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem meets (p : ∀ b, Fin (l b)) (i : ∀ b, Fin (k b))
    (hp : Num Γ (fun b => (p b).val)) (hi : Num Γ (fun b => (i b).val)) :
    Num Γ (fun b => bit ((A b).meets (p b) (i b))) :=
  anyBit (sameIndex hp (chooseNum h.left i hi)) (sameIndex hp (chooseNum h.right i hi))

theorem adjacent (i j : ∀ b, Fin (k b))
    (hi : Num Γ (fun b => (i b).val)) (hj : Num Γ (fun b => (j b).val)) :
    Num Γ (fun b => bit ((A b).adjacent (i b) (j b))) := by
  let test := fun b p => (A b).meets p (i b) ∧ (A b).meets p (j b)
  have hp := Num.finIndex Γ l
  refine bit_exists (q := test) h.parts ?_
  exact bit_and ((h.liftFin l).meets Sigma.snd (fun z => i z.1) hp (hi.liftFin l))
    ((h.liftFin l).meets Sigma.snd (fun z => j z.1) hp (hj.liftFin l))

end Regions
end GI.RAM.Quartic.Focus

