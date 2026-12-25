module

public import Isomorphism.LogSquared.ClassRAM.Route

@[expose] public section

/-! # Reading the length and source indices of a projected chain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

variable {T : α → Type} [∀ i, Group (T i)] [∀ i, DecidableEq (T i)]
    {n : α → ℕ} {f : ∀ i, T i →* Perm (n i)} {D : ∀ i, Star.Listing (T i)} {B : α → ℕ}

variable (hn : Num Γ n) (inj : ∀ i, Function.Injective (f i))
    (l : ∀ i, Star.Listing (T i)) (w : PermList Γ (fun i => (l i).elements.map (f i)))
    (x : ∀ i, T i) (hx : Scan.Table Γ (fun i => f i (x i)))
    {s : ∀ i, List (CosetPlay.Link (T i))} (u : ∀ i, Path (l i) (x i) (s i))
include hn inj w hx u

theorem depth : Num Γ (fun i => (s i).length) :=
  (indices hn inj l w x hx).count.congr fun i => (u i).length

theorem lookup (a : ∀ i, Fin (s i).length) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => ((u i).original (a i)).val) :=
  ((indices hn inj l w x hx).get (fun i => Fin.cast (u i).length.symm (a i)) ha).headField.congr
    fun _ => field_zero _ _

theorem low (a : ∀ i, Fin (s i).length) (ha : Num Γ (fun i => (a i).val))
    (g : ∀ i, T i) (hg : Scan.Table Γ (fun i => f i (g i))) :
    Num Γ (fun i => bit (g i ∈ ((s i).get (a i)).low.group)) := by
  apply (stabilizer hn inj l w x hx _ (lookup hn inj l w x hx u a ha)
    (fun i => ((u i).limit (a i)).le) g hg).congr
  intro i
  rw [(u i).read (a i)]
  rfl

theorem high (a : ∀ i, Fin (s i).length) (ha : Num Γ (fun i => (a i).val))
    (g : ∀ i, T i) (hg : Scan.Table Γ (fun i => f i (g i))) :
    Num Γ (fun i => bit (g i ∈ ((s i).get (a i)).high.group)) := by
  apply (stabilizer hn inj l w x hx _
    ((lookup hn inj l w x hx u a ha).add (Num.const _ 1))
    (fun i => (u i).limit (a i)) g hg).congr
  intro i
  rw [(u i).read (a i)]
  rfl

end GI.LogSquared.Wide.Wire.ClassPlay
end
