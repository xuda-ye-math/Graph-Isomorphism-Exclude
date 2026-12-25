module

public import Isomorphism.LogSquared.ClassRAM.Suffix

@[expose] public section

/-! # Membership tests in every subgroup of the short-class chain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

variable {T : α → Type} [∀ i, Group (T i)] [∀ i, DecidableEq (T i)]
    {n : α → ℕ} {f : ∀ i, T i →* Perm (n i)} {D : ∀ i, Star.Listing (T i)} {B : α → ℕ}

abbrev endpoint {G : Type} [Group G] [DecidableEq G] (A : Star.Listing G)
    (x : G) (j : ℕ) := Star.fixed (action x) ((points x A).drop j)

theorem stabilizer (hn : Num Γ n) (inj : ∀ i, Function.Injective (f i))
    (l : ∀ i, Star.Listing (T i)) (w : PermList Γ (fun i => (l i).elements.map (f i)))
    (x : ∀ i, T i) (hx : Scan.Table Γ (fun i => f i (x i)))
    (j : α → ℕ) (hj : Num Γ j) (le : ∀ i, j i ≤ (l i).elements.length)
    (g : ∀ i, T i) (hg : Scan.Table Γ (fun i => f i (g i))) :
    Num Γ (fun i => bit (g i ∈ (endpoint (l i) (x i) (j i)).group)) := by
  let r := fun i => (l i).elements.drop (j i)
  have a : PermList Γ (fun i => (r i).map (f i)) := by
    apply Word.congr (First.Quartic.Inflation.Solvable.dropList hn w hj
      (fun i => by rw [List.length_map]; exact le i))
    intro i
    simp only [r,List.map_drop]
  have t : PermList Γ (fun i => ((r i).map (fun y => y*x i*y⁻¹)).map (f i)) := by
    apply Word.congr (conjugate_rows hn r a x hx)
    intro i
    simp only [List.map_map,Function.comp_def]
  apply (centralizes hn inj _ t g hg).congr
  intro i
  exact congrArg bit (propext (suffix_iff (x i) (l i) (j i) (g i)).symm)

end GI.LogSquared.Wide.Wire.ClassPlay
end
