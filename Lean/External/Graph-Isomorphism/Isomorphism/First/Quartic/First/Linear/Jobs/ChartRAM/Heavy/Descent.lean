module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Select

@[expose] public section

/-!
# Replaying the entire heavy descent

The state is the list of generators of the current normal subgroup.
Every update is made on the original point set and returns at most
the square of the degree many generators. The bound on the workspace
therefore does not grow with the number of updates.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.Service GI.Vector.Affine.Search GI.Abelian.Heavy

variable {α : Type} {Γ : Formula.Context α} (v : α → Atom.View)
    (s : ∀ i, List (v i).G) (hs : ∀ i, listGroup (s i) = ⊤)
    (hn : Num Γ (fun i => (v i).n)) (hg : Shown Γ v s)
    (A B U W : ∀ i, NodeAt (v i)) (ha : Shown Γ v (fun i => (A i).gens))
    (hb : Shown Γ v (fun i => (B i).gens)) (hu : Shown Γ v (fun i => (U i).gens))
    (hw : Shown Γ v (fun i => (W i).gens))


include hn hg ha hb hu

theorem descend (h : ∀ i, (A i).group ≤ (U i).group) {m : α → ℕ} (hm : Num Γ m) :
    Shown Γ v (fun i => (Compute.descend (v i).D (s i) (hs i) (A i) (B i)
      (U i) (h i) (m i)).val.gens) := by
  let r := fun i k => Compute.descend (v i).D (s i) (hs i) (A i) (B i) (U i) (h i) k
  let w := fun i k => (Codec.permutation (v i).n).list.put ((r i k).val.gens.map (v i).act)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have hd : Num Δ (fun z => (v z.1).n) := hn.pull Prod.fst some (fun _ _ => rfl)
  have hj : Shown Δ (fun z => v z.1) (fun z => s z.1) :=
    Word.pull hg Prod.fst some (fun _ _ => rfl)
  have hh : Shown Δ (fun z => v z.1) (fun z => (A z.1).gens) :=
    Word.pull ha Prod.fst some (fun _ _ => rfl)
  have hk : Shown Δ (fun z => v z.1) (fun z => (B z.1).gens) :=
    Word.pull hb Prod.fst some (fun _ _ => rfl)
  have old : Shown Δ (fun z => v z.1) (fun z => (r z.1 z.2).val.gens) := Word.input Δ none
  have step : Word Δ (fun z => w z.1 (z.2+1)) :=
    update (Γ := Δ) (fun z => v z.1) (fun z => s z.1) (fun z => hs z.1) hd hj
      (fun z => A z.1) (fun z => B z.1) (fun z => (r z.1 z.2).val) hh hk old
      (fun z => (iterate_above _ _ _ (h z.1) z.2).trans (r z.1 z.2).property.ge)
  have sq := (hn.mul hn).congr (fun i => (pow_two (v i).n).symm)
  apply Word.iterate (v := w) hu hm step (Atom.Probe.space_num hn sq)
  intro i k _
  apply Atom.Probe.list_size
  rw [List.length_map,← (v i).size]
  exact (r i k).val.short

theorem recover (h : ∀ i, (A i).group ≤ (U i).group) :
    Shown Γ v (fun i =>
      (Compute.recover (v i).D (s i) (hs i) (A i) (B i) (U i) (h i)).gens) :=
  descend v s hs hn hg A B U ha hb hu h
    ((hn.mul hn).congr (n := fun i => Fintype.card (v i).X ^ 2)
      (fun i => by rw [pow_two,(v i).size]))

end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

