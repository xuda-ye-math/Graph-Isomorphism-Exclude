module

public import Isomorphism.First.Quartic.Ordinary.RowBall.Stage
public import GIReduce.Bound.Ordinary.Linked.Bundle

@[expose] public section

/-!
# Representing a connected component by its least row

Compute one ball of radius equal to the number of rows. Its least
member is the component head. Under the pushed action a head moves
to the head of its image, while nonheads remain fixed.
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

namespace Regions

variable (h : Regions Γ A)
include h

theorem component (i : ∀ b, Fin (k b)) (hi : Num Γ (fun b => (i b).val)) :
    Flags Γ (fun b => (A b).component (i b)) := by
  apply Word.congr (h.ball i hi h.rows)
  intro b
  simp only [Parts.component,Fintype.card_fin]

theorem head (i : ∀ b, Fin (k b)) (hi : Num Γ (fun b => (i b).val)) :
    Num Γ (fun b => ((A b).head (i b)).val) := by
  apply (Flags.select h.rows (h.component i hi) i hi).congr
  intro b
  have e : ((A b).component (i b)).Nonempty := ⟨i b,(A b).root _ _⟩
  rw [Flags.least,dite_eq_left e]
  rfl

theorem pushed (g : ∀ b, Q b) (hg : Scan.Table Γ (fun b => (ρ b).toPerm (g b))) :
    Scan.Table Γ (fun b => (A b).pushed.toPerm (g b)) := by
  let j := fun z : Σ b, Fin (k b) => (ρ z.1).toPerm (g z.1) z.2
  have hi := Num.finIndex Γ k
  have hj := (hg.liftFin k).apply (j := Sigma.snd) hi
  have head := (h.liftFin k).head Sigma.snd hi
  have next := (h.liftFin k).head j hj
  apply Scan.table h.rows
  apply ((sameIndex head hi).iteEq (Num.const _ 1) next hi).congr
  intro z
  simp only [bit_eq,RightAction.toPerm_apply,Parts.pushed,j]
  split <;> rfl

theorem pushedList (l : ∀ b, List (Q b))
    (hl : PermList Γ (fun b => (l b).map (ρ b).toPerm)) :
    PermList Γ (fun b => (l b).map (A b).pushed.toPerm) := by
  let v := fun b => (l b).length
  apply Atom.Probe.mapTables (l := l) (fun b => (A b).pushed.toPerm)
    (hl.count.congr fun _ => List.length_map _)
  exact (h.liftFin v).pushed (fun z => (l z.1).get z.2)
    (Atom.Probe.entries (l := l) (f := fun b => (ρ b).toPerm) hl h.rows)

end Regions
end GI.RAM.Quartic.Focus

