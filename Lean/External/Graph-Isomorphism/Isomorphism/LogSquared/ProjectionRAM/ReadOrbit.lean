module

public import Isomorphism.LogSquared.ProjectionRAM.Pick
public import GIMachine.First.Affine.Chart.Seed.Stages
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-! # Traverse a numbered orbit from its generator columns -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.Tables GI.RAM.First.Quartic.LabelScheme
namespace LocalRows
variable {G : α → Type} [∀ i, Group (G i)]
    {ρ : ∀ i, RightAction (G i) (Fin (n i))}
    {l : ∀ i, List (G i)} {z : ∀ i, Fin (n i)}

structure Read (Γ : Context α) (ρ : ∀ i, RightAction (G i) (Fin (n i)))
    (l : ∀ i, List (G i)) (z : ∀ i, Fin (n i)) : Prop where
  hn : Num Γ n
  hz : Num Γ (fun i => (z i).val)
  cols : PermList Γ (fun i => (l i).map (ρ i).toPerm)

namespace Read
variable (h : Read Γ ρ l z)
include h

theorem reps : PermList Γ (fun i => (Sift.orbitReps (ρ i) (z i) (l i)).map (ρ i).toPerm) := by
  apply First.Affine.Chart.Seed.stages ρ z (fun i => (ρ i).toPerm) l h.hn
    (cap := fun i => Fintype.card (Fin (n i))) (h.hn.congr fun _ => (Fintype.card_fin _).symm)
    h.cols (fun i => Sift.orbitReps_length _ _ _)
  intro β Δ e k he g y hg hy
  have d := h.hn.pull (Δ := Δ) e k he
  have r := h.hz.pull (Δ := Δ) e k he
  let j := fun i => z (e i)
  apply (bit_eq_num ((hg.inv d).apply (j := j) r) ((hy.inv d).apply (j := j) r)).congr
  intro i
  simp only [j,RightAction.inv_toPerm_apply,Fin.val_inj]

variable (hl : ∀ i, listGroup (l i) = ⊤)
theorem count : Num Γ (fun i => (Roster.orbit (ρ i) (l i) (hl i) (z i)).points.length) :=
  h.reps.count.congr fun _ => (List.length_map _).trans (List.length_map _).symm

theorem all : Num (Γ.bindFin (fun i => (Roster.orbit (ρ i) (l i) (hl i) (z i)).points.length))
    (fun a => ((Roster.orbit (ρ a.1) (l a.1) (hl a.1) (z a.1)).atRow a.2).val) := by
  let m := fun i => (Roster.orbit (ρ i) (l i) (hl i) (z i)).points.length
  let r := fun a : Σ i, Fin (m i) =>
    a.2.cast (show m a.1 = (Sift.orbitReps (ρ a.1) (z a.1) (l a.1)).length from List.length_map _)
  have p := Atom.Probe.get (l := fun a : Σ i, Fin (m i) =>
      Sift.orbitReps (ρ a.1) (z a.1) (l a.1)) (f := fun a => ⇑(ρ a.1).toPerm)
    (h.reps.liftFin m) (h.hn.liftFin m) (i := r) (Num.finIndex Γ m)
  apply ((p.inv (h.hn.liftFin m)).apply (j := fun a => z a.1) (h.hz.liftFin m)).congr
  intro a
  simp only [RightAction.inv_toPerm_apply,Roster.atRow,Roster.orbit,List.get_eq_getElem,List.getElem_map,r,Fin.val_cast]

end Read
end LocalRows

end GI.LogSquared.ProjectionRAM
end
