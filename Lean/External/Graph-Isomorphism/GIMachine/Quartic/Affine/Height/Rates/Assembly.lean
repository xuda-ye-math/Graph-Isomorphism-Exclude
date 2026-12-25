module

public import GIMachine.Quartic.Affine.Height.Rates.Recognize
public import GIMachine.Quartic.Affine.Height.Rates.Meanings

@[expose] public section

/-!
# Pricing a known simple projection

The only input to the recognition process is the target degree and
the images of the original generators in their original order. The
proof of surjectivity supplies the target generation invariant.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Height GI.Height.Compute GI.Service GI.Vector.Affine.Search

theorem rates_of (order : Orders) (trials : Trials) (profiles : Profiles) : Rates := by
  intro α Γ v s hs y hy
  let w := fun a => target (y a)
  let t := fun a => (s a).map (y a).p
  have ht (a : α) : listGroup (t a) = ⊤ := by
    rw [show t a = (s a).map (y a).p from rfl,listGroup_map,hs,
      Subgroup.map_top_of_surjective _ (y a).onto]
  have visible : Shown Γ w t := by
    apply Word.congr hy.images
    intro a
    exact congrArg (Codec.permutation (w a).n).list.put
      (List.map_map (l := s a) (f := (y a).p) (g := (target (y a)).act)).symm
  let _ : ∀ a, IsSimpleGroup (w a).G := fun a => (y a).simple
  let _ : ∀ a, Group.IsPerfect (w a).G := fun a => (y a).perfect
  have d := recognized order trials profiles w t ht hy.degree visible
  obtain ⟨cost,inner,later⟩ := fees w t ht (order w t hy.degree visible) d
  let r := fun a => (y a).rate pricer (s a) (hs a)
  refine ⟨cost.congr (fun a => (r a).exact_cost.symm),inner.congr ?_,later.congr ?_⟩
  · intro a
    exact congrArg bit (propext (r a).exact_test.symm)
  intro a
  exact congrArg (fun x => bit (x = true)) ((y a).later_eq (s a) (hs a)).symm

end GI.RAM.First.Quartic.Inflation.Affine.Height
