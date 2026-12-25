module

public import Isomorphism.First.Quartic.Ordinary.RowAgree.Cuts
public import GIMachine.Quartic.Aligned.Common.Transport

@[expose] public section

/-!
# Restriction to a generator list

The new source list is the same ordered list lifted into its subgroup.
The computed lift in the second subgroup synchronizes the two
representatives at the level of their top actions.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height GI.Height.Alignment
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {d m n : α → ℕ}
    {G Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {M : ∀ i, Numbered (d i) (m i) (G i)}

theorem restrictColumn {f : ∀ i, G i →* Perm (n i)} (h : Column Γ M f)
    (s : ∀ i, List (G i)) (hs : PermList Γ (fun i => (s i).map (M i).action)) :
    Column Γ (fun i => (M i).subgroup (listGroup (s i)) (s i) rfl)
      (fun i => (f i).comp (listGroup (s i)).subtype) :=
  ⟨h.degree,h.size,Word.congr hs (fun i => congrArg (Codec.permutation (m i)).list.put
    (subgroup_list (M i) _ (s i) rfl).symm),
    Word.congr (h.transfer s hs) (fun i => congrArg (Codec.permutation (n i)).list.put
      (viewed_list _ (s i) rfl (f i)).symm)⟩

theorem sync {N : ∀ i, Numbered (d i) (n i) (Q i)} (f : ∀ i, G i →* Q i)
    (h : Column Γ M (fun i => (N i).action.comp (f i)))
    (s : ∀ i, List (G i)) (hs : PermList Γ (fun i => (s i).map (M i).action))
    (u v : ∀ i, G i)
    (hu : Scan.Table Γ (fun i => (M i).action (u i)))
    (hv : Scan.Table Γ (fun i => (M i).action (v i))) :
    let S := fun i => (M i).subgroup (listGroup (s i)) (s i) rfl
    let p := fun i => (f i).comp (listGroup (s i)).subtype
    Scan.Table Γ (fun i => (M i).action
      ((((S i).lifting (N i) (p i)).pick (f i (u i) * (f i (v i))⁻¹)).val * v i)) := by
  intro S p
  let y := fun i => f i (u i) * (f i (v i))⁻¹
  have hy : Scan.Table Γ (fun i => (N i).action (y i)) := by
    apply Word.congr ((h.element u hu).mul ((h.element v hv).inv h.size) h.size)
    intro i
    simp only [y,map_mul,map_inv,MonoidHom.comp_apply]
  have a := restrictColumn h s hs
  have z := Pullback.preimage (fun i => (S i).action) (fun i => (N i).action)
    (fun i => (S i).injective) (fun i => (N i).injective) p (fun i => (S i).gens)
    h.degree h.size a.source a.image y hy
  apply Word.congr (z.mul hv h.degree)
  intro i
  dsimp only
  rw [map_mul]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

