module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Response
public import GIMachine.First.Image.Operations

@[expose] public section

/-!
# Conjugating a list in the normal kernel
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Response

open GI.RAM GI.RAM.Formula GI.Faithful GI.RAM.First GI.RAM.First.Image
open GI.RAM.ShortRead GI.Quartic.Large.Linear

variable {α : Type} {Γ : Formula.Context α} {G : α → Type} [∀ i, Group (G i)]
    {n k : α → ℕ} (f : ∀ i, G i →* Perm (n i))

theorem map_conjugate {U : Type} [Group U] {H : Subgroup U} [H.Normal] {m : ℕ}
    (φ : U →* Perm m) (x : U) (ys : List H) :
    (ys.map (φ.comp H.subtype)).map (fun y => φ x * y * (φ x)⁻¹) =
      (ys.map (MulAut.conjNormal x)).map (φ.comp H.subtype) := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro g _
  change φ x * φ g.val * (φ x)⁻¹ = φ (x * g.val * x⁻¹)
  rw [map_mul,map_mul,map_inv]

theorem conjugate (H : ∀ i, Subgroup (G i)) [∀ i, (H i).Normal]
    (x : ∀ i, G i) (ys : ∀ i, List (H i)) (hn : Num Γ n)
    (hx : Scan.Table Γ (fun i => f i (x i)))
    (hy : PermList Γ (fun i => (ys i).map ((f i).comp (H i).subtype))) :
    PermList Γ (fun i => ((ys i).map (MulAut.conjNormal (x i)⁻¹)).map
      ((f i).comp (H i).subtype)) := by
  have hi : Scan.Table Γ (fun i => f i (x i)⁻¹) := by
    apply Word.congr (hx.inv hn)
    intro i
    simp only [map_inv]
  apply Word.congr (hy.conjugates hi hn)
  intro i
  exact congrArg (Codec.permutation _).list.put (map_conjugate (f i) (x i)⁻¹ (ys i))

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Response

