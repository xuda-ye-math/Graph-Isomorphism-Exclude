module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Assembly.Roster

@[expose] public section

/-!
# The pointwise stabilizer of a list of corrected labels

The auxiliary orbit is numbered by a product of representatives
above the kernel conjugates. Pruning affects only the numbering.
The list used by the fixer contains exactly the requested labels.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

theorem right_product {α : Type} {Γ : Formula.Context α} {n : α → ℕ}
    {l : ∀ i, List (Perm (n i))} {g : ∀ i, Perm (n i)}
    (hl : PermList Γ l) (hg : Scan.Table Γ g) (hn : Num Γ n) :
    PermList Γ (fun i => (l i).map (fun t => t * g i)) := by
  let k := fun i => (l i).length
  exact hl.map (f := fun i t => t * g i) ((hl.entries hn).mul
    (hg.liftFin k) (hn.liftFin k))

variable {α β : Type} {Γ : Formula.Context α} {x : α → Pass}
    {D : ∀ i, (x i).Supply}

namespace Supplied

variable (h : Supplied Γ x D)
include h

theorem products : PermList Γ (fun i => ((x i).products (D i)).map (x i).u) := by
  let k := fun i => (((x i).roster (D i)).map (x i).u).length
  have hp := right_product (h.labels.liftFin k) (h.roster.entries h.known.scene.degree)
    (h.known.scene.degree.liftFin k)
  apply Word.congr (h.roster.cross h.labels (f := fun _ a t => t*a) hp)
  intro i
  simp only [Pass.products,List.map_flatMap,List.flatMap_map,List.map_map,
    Function.comp_def,map_mul]
  rfl

theorem catalog : Numbered Γ (fun i => (x i).catalog (D i)) :=
  ⟨h.known.scene.degree,h.products,conjugate_matches (x := x)
    (fun i => (D i).V) (fun i => (D i).vs) (fun i => (D i).hv) h.known.scene.degree h.upper⟩

local instance dec (i : α) : DecidableEq ((x i).Ω (D i)) := (x i).decΩ (D i)
local instance fin (i : α) : Fintype ((x i).Ω (D i)) := (x i).finΩ (D i)

theorem fixer (l : ∀ i, List (x i).H) (hl : PermList Γ (fun i => (l i).map (x i).u)) :
    PermList Γ (fun i => ((D i).toFlag.fixer (x i).ρ (x i).a.R.points
      (x i).js (l i)).map (x i).u) := by
  let e := fun i => ((x i).catalog (D i)).number
  let ys := fun i => (l i).map ((x i).mark (D i))
  have hy : Word Γ (fun i => Codec.nat.list.put ((ys i).map fun y => (e i y).val)) := by
    apply (h.catalog.points l hl).congr
    intro i
    exact congrArg Codec.nat.list.put (List.map_map (f := (x i).mark (D i))
      (g := fun y => (e i y).val) (l := l i)).symm
  exact kernel (fun i => (x i).u) (fun i => (x i).ρ) (fun i => (x i).faithful)
    (fun i => (x i).a.v) (fun i => (x i).a.R.points) (fun i => (x i).σ (D i)) e ys
    (fun i => (x i).js) h.known.project h.known.extend h.catalog.size h.known.scene.points
    hy h.known.terminal (h.catalog.convert.list _ h.known.terminal)

end Supplied
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

