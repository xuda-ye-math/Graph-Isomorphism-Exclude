module

public import GIE.Actions.Encode

@[expose] public section

/-! # An induced action with one distinguished row -/

noncomputable section
namespace GIE.Actions

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]

theorem attached_apply {U V : Type} [Group U] [Group V] {u v r : ℕ}
    (ρ : U →* Maps r) (a : U →* Maps u) (c : V →* Maps v) (g : U) (h : V) :
    attached ρ a c (g,h) = combine (ρ g) (gridPerm (a g) (c h)) := rfl

variable {D : ∀ i, Acting (G i) (n i) (t i)} {E : ∀ i, Acting (H i) (m i) (t i)}

theorem action (x : Present Γ D) (y : Present Γ E) (hb : Num Γ b)
    (ρ : ∀ i, G i →* Maps (b i)) (h : PermList Γ (fun i => (D i).gens.map (ρ i))) :
    PermList Γ (fun i => (together (D i) (E i)).gens.map
      (attached (ρ i) (D i).embedding (E i).embedding)) := by
  let u i := (D i).gens.length
  let v i := (E i).gens.length
  have p := mapped_entry (fun i => (D i).gens) (fun i => (D i).embedding) x.perms x.degree
  have q := mapped_entry (fun i => (E i).gens) (fun i => (E i).embedding) y.perms y.degree
  have r := mapped_entry (fun i => (D i).gens) (fun i => ρ i) h hb
  apply factors (D := D) (E := E)
  · apply Atom.Probe.mapTables (l := fun i => (D i).gens) _ x.count
    have j := grid_word (x.degree.liftFin u) (y.degree.liftFin u) p
      (Scan.Table.identity (y.degree.liftFin u))
    exact Word.congr (combine_word (hb.liftFin u) ((x.degree.mul y.degree).liftFin u) r j)
      fun _ => by simp only [attached_apply,map_one]
  · apply Atom.Probe.mapTables (l := fun i => (E i).gens) _ y.count
    have j := grid_word (x.degree.liftFin v) (y.degree.liftFin v)
      (Scan.Table.identity (x.degree.liftFin v)) q
    exact Word.congr (combine_word (hb.liftFin v) ((x.degree.mul y.degree).liftFin v)
      (Scan.Table.identity (hb.liftFin v)) j) fun _ => by simp only [attached_apply,map_one]

theorem extract {g : ∀ i, Maps (n i)} {h : ∀ i, Maps (m i)} (hn : Num Γ n)
    (w : Scan.Table Γ (fun i => combine (g i) (h i))) : Scan.Table Γ g := by
  apply Scan.table hn
  have a := (w.liftFin n).apply (j := fun z => z.2.castAdd (m z.1)) (Num.finIndex _ n)
  exact a.congr fun _ => by rw [left_apply]; rfl

end GIE.Actions
