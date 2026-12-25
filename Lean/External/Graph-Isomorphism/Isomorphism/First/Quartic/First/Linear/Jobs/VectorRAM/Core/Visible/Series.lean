module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Roots
public import GIMachine.Quartic.Affine.Nonprincipal.Section

@[expose] public section

/-!
# Computing each derived term and testing inclusion in the center
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Core

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.FiniteAlgebra.Transport GI.Tables GI.Service
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Relative
open GI.Quartic.Large.Linear.Jobs.Transport (Query)
open scoped IsMulCommutative

namespace Visible

open GI.Vector.Affine.Search

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

variable (input : Ready Γ x) (s : ∀ i, Core.State (x i)) (known : Recorded Γ x s)
    (one : ∀ i, (s i).OneType)
    (r : ∀ i, (x i).A.CoreRadical (s i).E)
    (hr : Word Γ (fun i => listWord (x i) (r i).rows.gens))

abbrev derived (q : Jobs.Transport.Query) (u : Core.State q)
    (a : q.A.CoreRadical u.E) (m : ℕ) := a.rows.step a.info.stable m

include input in
theorem commutators (b : ∀ i, Node (x i).N.G (Fintype.card (x i).P))
    (hb : Word Γ (fun i => listWord (x i) (b i).gens)) :
    Word Γ (fun i => listWord (x i)
      ((b i).derived (x i).N.domain (x i).N.gens (x i).N.generated).gens) := by
  have gen : PermList Γ (fun i => (x i).N.gens.map (cover (x i).N)) := input.data.columns.gens
  have old : PermList Γ (fun i => (b i).gens.map (cover (x i).N)) := hb
  have hn := input.data.degree
  apply Word.congr (gen.normal (old.commutators old hn) hn)
  intro i
  have e := Image.normal_map (x i).N.domain.ρ (x i).N.domain.faithful
    (x i).N.domain.points (x i).N.domain.covers (cover (x i).N) (x i).N.numberedDomain.faithful
    (Initial.view (x i)).size (x i).N.gens (NormalList.commutators (b i).gens (b i).gens)
  rw [Atom.Grow.commutators_map] at e
  exact congrArg (Codec.permutation (x i).n).list.put e.symm

include input hr in
theorem series {n : α → ℕ} (hn : Num Γ n) :
    Word Γ (fun i => listWord (x i) (derived (x i) (s i) (r i) (n i)).gens) := by
  let u := fun i => derived (x i) (s i) (r i)
  let w := fun i j => listWord (x i) (u i j).gens
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have k : Ready Δ (fun z => x z.1) := input.pull Prod.fst some (fun _ _ => rfl)
  have old : Word Δ (fun z => w z.1 z.2) := Word.input Δ none
  have step : Word Δ (fun z => w z.1 (z.2+1)) :=
    commutators k (fun z => u z.1 z.2) old
  have cap := Atom.Probe.space_num input.data.degree
    ((input.data.degree.mul input.data.degree).congr fun _ => (pow_two _).symm)
  refine Word.iterate (v := w) hr hn step cap ?_
  intro i j _
  apply Atom.Probe.list_size
  rw [List.length_map]
  exact (u i j).short

include input known hr in
theorem test {n : α → ℕ} (hn : Num Γ n) :
    Num Γ (fun i => bit ((s i).check (r i) (n i) = true)) := by
  have ht : PermList Γ (fun i =>
      (derived (x i) (s i) (r i) (n i)).gens.map (cover (x i).N)) :=
    series input s r hr hn
  have hb : PermList Γ (fun i => (s i).base.gens.map (cover (x i).N)) := known.base
  apply (ht.included hb input.data.degree).congr
  intro i
  apply congrArg bit
  apply propext
  dsimp only [derived,CoreSearch.check,CoreRows.test]
  rw [Node.includes_iff,listGroup_map,listGroup_map,
    Subgroup.map_le_map_iff_of_injective (x i).N.numberedDomain.faithful,(s i).base.generated]
  rfl

end Visible

namespace Ready

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

variable (input : Ready Γ x) (s : ∀ i, Core.State (x i)) (known : Recorded Γ x s)
    (one : ∀ i, (s i).OneType)
    (r : ∀ i, (x i).A.CoreRadical (s i).E)
    (hr : Word Γ (fun i => listWord (x i) (r i).rows.gens))

include input known hr in
theorem check : Num Γ (fun i => bit ((s i).check (r i) 0 = true)) :=
  Visible.test input s known r hr (Num.const _ 0)

end Ready

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core
