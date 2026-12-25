module

public import GIMachine.First.Quartic.LabelScheme.Domains
public import GIMachine.First.Atom.Lift.Result

@[expose] public section

/-!
# Recovering label actions

The supplied columns align a faithful action with the point or cluster
action on the same generating list. A transfer recovers images of
arbitrary group elements given just their faithful permutations.
-/

noncomputable section

namespace GI.RAM.First.Quartic.LabelScheme

open GI.Tables Formula Image
open GI.Faithful (Numbered Perm)

variable {α : Type} {Γ : Context α} {s d n : α → ℕ}
    {H : α → Type} [∀ i, Group (H i)]
    {R : ∀ i, Numbered (d i) (s i) (H i)} {ρ : ∀ i, RightAction (H i) (Fin (n i))}

structure Actions (Γ : Context α) {s d n : α → ℕ}
    {H : α → Type} [∀ i, Group (H i)]
    (R : ∀ i, Numbered (d i) (s i) (H i)) (ρ : ∀ i, RightAction (H i) (Fin (n i))) : Prop where
  size : Num Γ s
  degree : Num Γ n
  columns : Word Γ (fun i => Restriction.columns (R i) (ρ i))

namespace Actions

theorem pull {β : Type} {Δ : Context β} (h : Actions Γ R ρ) (e : β → α)
    (r : Γ.Key → Δ.Key) (hr : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Actions Δ (fun z => R (e z)) (fun z => ρ (e z)) :=
  ⟨h.size.pull e r hr, h.degree.pull e r hr, h.columns.pull e r hr⟩

theorem liftFin (h : Actions Γ R ρ) (k : α → ℕ) :
    Actions (Γ.bindFin k) (fun z => R z.1) (fun z => ρ z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem transfer (h : Actions Γ R ρ) (l : ∀ i, List (H i))
    (hl : PermList Γ (fun i => (l i).map (R i).action)) :
    PermList Γ (fun i => (l i).map (ρ i).toPerm) := by
  let xs := fun i => (R i).gens.map ((R i).action.prod (ρ i).toPerm)
  have batch : Scan.Batch Γ xs := h.columns
  have first := Atom.Probe.mapTables (l := xs) (fun _ => Prod.fst)
    batch.count (batch.entries h.size h.degree).left
  have second := Atom.Lift.project h.size h.degree batch
  apply Atom.Lift.transfer (fun i => (R i).action) (fun i => (ρ i).toPerm)
    (fun i => (R i).injective) (fun i => (R i).gens) l (fun i => (R i).generated)
    h.size h.degree _ _ hl
  · simpa only [xs,List.map_map,Function.comp_def,MonoidHom.prod_apply] using first
  · simpa only [xs,List.map_map,Function.comp_def,MonoidHom.prod_apply] using second

theorem table (h : Actions Γ R ρ) (g : ∀ i, H i)
    (hg : Scan.Table Γ (fun i => (R i).action (g i))) :
    Scan.Table Γ (fun i => (ρ i).toPerm (g i)) := by
  apply Word.congr (h.transfer (fun i => [g i]) ((PermList.empty s).cons hg)).data
  intro i
  simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]

end Actions

end GI.RAM.First.Quartic.LabelScheme
