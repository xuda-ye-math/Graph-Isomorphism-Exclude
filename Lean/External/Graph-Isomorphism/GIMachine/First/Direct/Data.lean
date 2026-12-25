module

public import GIMachine.First.Direct.Wide
public import GIMachine.First.Image.Lists
public import GIMachine.First.Scan.Columns
public import GIReduce.Table.Fixed.Estimates.Radical.Joint

@[expose] public section

/-!
# Visible input of the first nonabelian direct section

The ambient list and both endpoints retain the simultaneous action
on rows. The seed is recorded by a single lifted element and two
ordered lists in the faithful ambient action.
-/

namespace GI.RAM.First.Direct

open Formula GI.Tables GI.Tables.Fixed.Joint

variable {α : Type} {d s : α → ℕ} {H : α → Type} [∀ i, Group (H i)]

structure Given (Γ : Context α) (u : ∀ i, Section (d i) (s i) (H i)) : Prop where
  size : Num Γ s
  rows : Num Γ (fun i => (u i).n)
  ambient : Scan.Batch Γ (fun i =>
    (u i).base.gens.map ((u i).base.action.prod (u i).source.toPerm))
  upper : Scan.Batch Γ (fun i =>
    (u i).factor.upper.map ((u i).base.action.prod (u i).source.toPerm))
  lower : Scan.Batch Γ (fun i =>
    (u i).factor.lower.map ((u i).base.action.prod (u i).source.toPerm))
  single : ∀ i, (u i).orbits.count = 1

structure Seeded (Γ : Context α) (u : ∀ i, Section (d i) (s i) (H i))
    (w : ∀ i, (u i).Seed) : Prop where
  marker : Scan.Table Γ (fun i => (u i).upperBase.action (w i).g)
  root : Image.PermList Γ (fun i => (w i).gens.map (u i).upperBase.action)
  reps : Image.PermList Γ (fun i => (w i).reps.map (u i).base.action)

end GI.RAM.First.Direct
