module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Run

@[expose] public section

/-!
# Reading a heavy generator list

The branch on a failed test returns the empty list. In the other
branch the output is the literal list from the accepted node.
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


include hn hg ha

theorem output :
    Shown Γ v (fun i =>
      ((Compute.run (v i).D (s i) (hs i) (A i)).map (fun t => t.gens)).getD []) := by
  let R := fun i => Compute.run (v i).D (s i) (hs i) (A i)
  let P := fun i => (R i).isSome = true
  refine cases_word (decided v s hs hn hg A ha) ?_ ?_
  · let e := @Subtype.val α P
    choose W hw using fun z : Subtype P => Option.isSome_iff_exists.mp z.property
    have hW := accepted (fun z => v (e z)) (fun z => s (e z)) (fun z => hs (e z))
      (hn.reindex e) (hg.reindex e) (fun z => A (e z)) W (ha.reindex e) hw
    apply Word.congr hW
    intro z
    dsimp only
    rw [show Compute.run (v z.val).D (s z.val) (hs z.val) (A z.val) = some (W z) from hw z]
    rfl
  apply Word.congr (PermList.empty fun z => (v z.val).n)
  intro z
  have hR : Compute.run (v z.val).D (s z.val) (hs z.val) (A z.val) = none :=
    Option.not_isSome_iff_eq_none.mp z.property
  dsimp only
  rw [hR]
  rfl

end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

