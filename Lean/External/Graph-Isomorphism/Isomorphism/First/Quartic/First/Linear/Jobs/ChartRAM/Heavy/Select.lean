module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Nodes

@[expose] public section

/-!
# Selecting the projections for one descent step

A projection is relevant if the bracket has nontrivial image. Testing
the image of the supplied bracket generators suffices. The intersection
routine reads all projections in their original order and ignores the
ones with trivial image.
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


include ha in
theorem inside (h : ∀ i, (A i).group ≤ (W i).group) :
    Shown Γ (fun i => (v i).restrict (W i).group)
      (fun i => (Compute.inside (A i) (W i) (h i)).gens) := by
  apply Word.congr ha
  intro i
  apply congrArg (Codec.permutation _).list.put
  change _ = (liftList (W i).group (A i).gens ((A i).generated.le.trans (h i))).map
    ((v i).act ∘ (W i).group.subtype)
  rw [← List.map_map,liftList_map]

include hn hg hb hs in
theorem relevant (y : ∀ i, MapAt (v i)) (hy : Known Γ v s y) :
    Num Γ (fun i => bit (Compute.relevant (B i) (y i) = true)) := by
  have ht := hy.transfer hs hn hg (fun i => (B i).gens) hb
  apply (bit_not (ht.included (PermList.empty _) hy.degree)).congr
  intro i
  simp only [Compute.relevant_iff,listGroup_map,(B i).generated,
    show listGroup ([] : List (GI.Faithful.Perm (Affine.Height.target (y i)).n)) = ⊥ from by simp [listGroup],
    le_bot_iff,Subgroup.map_eq_bot_iff,Affine.Height.action]
  erw [MonoidHom.ker_comp_of_injective _ _ (Affine.Height.target (y i)).faithful]
  rfl

include hn hg ha hb in
theorem select :
    Shown Γ v (fun i => Compute.select (v i).D (s i) (hs i) (A i) (B i)) := by
  have h := enumerates v s hs A hn hg ha
  let m := fun i => (GI.Height.Compute.simpleMaps (v i).D (s i) (hs i) (A i)).length
  let p := fun i => Compute.relevant (B i)
  have hp := relevant (Γ := Γ.bindFin m) (fun z => v z.1) (fun z => s z.1)
    (fun z => hs z.1) (hn.liftFin m) (hg.liftFin m) (fun z => B z.1) (hb.liftFin m) _ h.items
  exact h.intersection hs hn hg p hp _ (initialList hn hg A ha)

include hn hg ha hb hw in
theorem update (h : ∀ i, (A i).group ≤ (W i).group) :
    Shown Γ v (fun i => (Compute.update (v i).D (s i) (hs i) (A i) (B i) (W i) (h i)).gens) := by
  let u := fun i => (v i).restrict (W i).group
  let c := fun i => Compute.bracket (v i).D (B i) (W i) (s i) (hs i)
  let r := fun i => Compute.inside (c i) (W i) (Subgroup.commutator_le_right _ _)
  have hr := inside v c W (bracket v s hs hn hg B W hb hw)
    (fun i => Subgroup.commutator_le_right _ _)
  have hl := inside v A W ha h
  have hu : Shown Γ u (fun i => Compute.full (W i)) :=
    expand (v := v) (fun i => (W i).group) (fun i => (W i).generated) hw
  have hz := select u _ (fun i => Compute.generated (W i)) hn hu
    (fun i => Compute.inside (A i) (W i) (h i)) r hl hr
  exact flatten v (fun i => (W i).group) _ hz

end GI.Quartic.Large.Linear.Jobs.ChartRAM.Heavy

