module

public import GIE.Actions.Product
public import GIE.Records.Join
public import GIE.Columns.Indices
public import GIE.Candidates.Read

@[expose] public section

/-! # Only generators of each factor are written -/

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

theorem grid_word {f : ∀ i, Maps (n i)} {g : ∀ i, Maps (m i)}
    (hn : Num Γ n) (hm : Num Γ m) (hf : Scan.Table Γ f) (hg : Scan.Table Γ g) :
    Scan.Table Γ (fun i => gridPerm (f i) (g i)) := by
  let v i := n i*m i
  apply Scan.table (hn.mul hm)
  obtain ⟨a,b⟩ := digits (m := fun z => n z.1) (j := Sigma.snd) (hm.liftFin v) (Num.finIndex Γ v)
  have x := (hf.liftFin v).apply (j := fun z => z.2.divNat) a
  have y := (hg.liftFin v).apply (j := fun z => z.2.modNat) b
  exact y.add ((hm.liftFin v).mul x)

theorem block_apply {U V : Type} [Group U] [Group V] {u v : ℕ} (a : U →* Maps u) (b : V →* Maps v) (g : U) (h : V) :
    block a b (g,h) = combine (a g) (b h) := rfl

variable {D : ∀ i, Acting (G i) (n i) (t i)} {E : ∀ i, Acting (H i) (m i) (t i)}

theorem factors {a : ∀ i, G i × H i →* Maps (b i)}
    (x : PermList Γ (fun i => (D i).gens.map fun g => a i (g,1)))
    (y : PermList Γ (fun i => (E i).gens.map fun g => a i (1,g))) :
    PermList Γ (fun i => (together (D i) (E i)).gens.map (a i)) := by
  apply Word.congr (PermList.append x y)
  intro i
  simp only [together,productGenerators,List.map_map,List.map_append]
  rfl

theorem present (x : Present Γ D) (y : Present Γ E) :
    Present Γ (fun i => together (D i) (E i)) := by
  let u i := (D i).gens.length
  let v i := (E i).gens.length
  have p := mapped_entry (fun i => (D i).gens) (fun i => (D i).embedding) x.perms x.degree
  have q := mapped_entry (fun i => (E i).gens) (fun i => (E i).embedding) y.perms y.degree
  refine ⟨x.param,x.degree.add y.degree,factors (D := D) (E := E)
    (a := fun i => block (D i).embedding (E i).embedding) ?_ ?_⟩
  · apply Atom.Probe.mapTables (l := fun i => (D i).gens) _ x.count
    exact Word.congr (combine_word (x.degree.liftFin u) (y.degree.liftFin u) p
      (Scan.Table.identity (y.degree.liftFin u))) fun z => by simp only [block_apply,map_one]
  · apply Atom.Probe.mapTables (l := fun i => (E i).gens) _ y.count
    exact Word.congr (combine_word (x.degree.liftFin v) (y.degree.liftFin v)
      (Scan.Table.identity (x.degree.liftFin v)) q) fun z => by simp only [block_apply,map_one]

end GIE.Actions
