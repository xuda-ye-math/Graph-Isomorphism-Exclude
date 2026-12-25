module

public import Isomorphism.LogSquared.ClassRAM.Tables

@[expose] public section

/-! # Testing a nonidentity marker against the class-size limit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

variable {T : α → Type} [∀ i, Group (T i)] [∀ i, DecidableEq (T i)]
    {n : α → ℕ} {f : ∀ i, T i →* Perm (n i)} {D : ∀ i, Star.Listing (T i)} {B : α → ℕ}

theorem eligible (hn : Num Γ n) (inj : ∀ i, Function.Injective (f i))
    (l : ∀ i, Star.Listing (T i))
    (w : PermList Γ (fun i => (l i).elements.map (f i))) (b : Num Γ B)
    (x : ∀ i, T i) (hx : Scan.Table Γ (fun i => f i (x i))) :
    Num Γ (fun i => bit (cheap (l i) (B i) (x i) = true)) := by
  let r := fun i => (l i).elements
  have t := (classes hn inj r w x hx).count.congr (fun _ => List.length_map _)
  have bound : Num Γ (fun i => bit ((Models.conjugates (r i) (x i)).length ≤ B i)) := by
    apply (t.iteLe b (Num.const _ 1) (Num.const _ 0)).congr
    intro i
    split
    · exact (bit_true ‹_›).symm
    · exact (bit_false ‹_›).symm
  apply (bit_and (bit_not (QuarticProjection.identity f inj hn (g := x) hx)) bound).congr
  intro i
  simp only [cheap,decide_eq_true_eq,ne_eq,r]

theorem nonempty (l : ∀ i, Star.Listing (T i)) (b : α → ℕ)
    (u : ∀ i, ShortClass.Has (T i) (b i)) (i : α) :
    0 < ((l i).elements.filter (cheap (l i) (b i))).length := by
  obtain ⟨x,hx,hc⟩ := u i
  apply List.length_pos_of_mem (a := x)
  apply List.mem_filter.mpr
  refine ⟨(l i).all x,?_⟩
  exact decide_eq_true (And.intro hx (by rwa [Models.conjugates_size (l i).all]))

end GI.LogSquared.Wide.Wire.ClassPlay
end
