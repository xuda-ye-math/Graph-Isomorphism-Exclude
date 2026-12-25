module

public import GIMachine.First.Direct.Data
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Carrying direct-section data into formula loops and branches
-/

namespace GI.RAM.First.Direct

open Formula GI.Tables GI.Tables.Fixed.Joint

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {d s : α → ℕ} {H : α → Type} [∀ i, Group (H i)]
    {u : ∀ i, Section (d i) (s i) (H i)} {w : ∀ i, (u i).Seed}

theorem Given.pull (h : Given Γ u) (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Given Δ (fun z => u (e z)) :=
  ⟨h.size.pull e r hr,h.rows.pull e r hr,Word.pull h.ambient e r hr,
    Word.pull h.upper e r hr,Word.pull h.lower e r hr,fun z => h.single (e z)⟩

theorem Seeded.pull (h : Seeded Γ u w) (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Seeded Δ (fun z => u (e z)) (fun z => w (e z)) :=
  ⟨Word.pull h.marker e r hr,Word.pull h.root e r hr,Word.pull h.reps e r hr⟩

theorem Given.liftFin (h : Given Γ u) (n : α → ℕ) :
    Given (Γ.bindFin n) (fun z => u z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem Seeded.liftFin (h : Seeded Γ u w) (n : α → ℕ) :
    Seeded (Γ.bindFin n) (fun z => u z.1) (fun z => w z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem Given.reindex (h : Given Γ u) (e : β → α) :
    Given (Γ.reindex e) (fun z => u (e z)) :=
  h.pull e id (fun _ _ => rfl)

theorem Seeded.reindex (h : Seeded Γ u w) (e : β → α) :
    Seeded (Γ.reindex e) (fun z => u (e z)) (fun z => w (e z)) :=
  h.pull e id (fun _ _ => rfl)

theorem Given.read (h : Given Γ u) (l : ∀ i, List (H i))
    (hl : Scan.Batch Γ (fun i => (l i).map ((u i).base.action.prod (u i).source.toPerm))) :
    Image.PermList Γ (fun i => (l i).map (u i).base.action) := by
  have v := Atom.Probe.mapTables (l := fun i =>
    (l i).map ((u i).base.action.prod (u i).source.toPerm))
    (fun _ => Prod.fst) hl.count (hl.entries h.size h.rows).left
  apply Word.congr v
  intro i
  simp only [List.map_map,Function.comp_def,MonoidHom.prod_apply]

theorem Seeded.count (h : Seeded Γ u w) :
    Num Γ (fun i => (w i).reps.length) :=
  h.reps.count.congr (fun _ => List.length_map _)

end GI.RAM.First.Direct
