module

public import Isomorphism.LogSquared.ClassRAM.Drops

@[expose] public section

/-! # Reading the positions of all strict steps in the conjugacy chain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

variable {T : α → Type} [∀ i, Group (T i)] [∀ i, DecidableEq (T i)]
    {n : α → ℕ} {f : ∀ i, T i →* Perm (n i)} {D : ∀ i, Star.Listing (T i)} {B : α → ℕ}

abbrev number {k : ℕ} (j : Fin k) := Codec.nat.put j.val ++ []

theorem keep_positions {k : α → ℕ} (hk : Num Γ k) (p : ∀ i, Fin (k i) → Bool)
    (t : Num (Γ.bindFin k) (fun i => bit (p i.1 i.2 = true))) :
    Archive.Visible Γ (fun _ => number) (fun i => (List.finRange (k i)).filter (p i)) := by
  let l := fun i => List.finRange (k i)
  let n := fun i => (l i).length
  have a : Archive.Visible Γ (fun _ => number) l := by
    apply Archive.visible (hk.congr fun _ => List.length_finRange.symm)
    apply (Num.finIndex Γ n).put.congr
    intro i
    simp only [number,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast,List.append_nil]
  apply a.filter
  let e := fun z : Σ i, Fin (n i) => (⟨z.1,(l z.1).get z.2⟩ : Σ i, Fin (k i))
  apply t.pull (Δ := Γ.bindFin n) e id
  rintro (_|_) z
  · simp only [e,l,List.get_eq_getElem,List.getElem_finRange]
    rfl
  rfl

theorem indices (hn : Num Γ n) (inj : ∀ i, Function.Injective (f i))
    (l : ∀ i, Star.Listing (T i)) (w : PermList Γ (fun i => (l i).elements.map (f i)))
    (x : ∀ i, T i) (hx : Scan.Table Γ (fun i => f i (x i))) :
    Archive.Visible Γ (fun _ => number)
      (fun i => selected (l i) (action (x i)) (points (x i) (l i))) := by
  let k := fun i => (points (x i) (l i)).length
  have hk : Num Γ k := w.count.congr (fun i => (List.length_map _).trans (List.length_map _).symm)
  apply keep_positions hk
  exact changes_at (Γ := Γ.bindFin k) (T := fun i => T i.1) (f := fun i => f i.1)
    (hn.liftFin k) (fun i => inj i.1) (fun i => l i.1) (w.liftFin k)
    (fun i => x i.1) (Word.liftFin hx k) Sigma.snd (Num.finIndex Γ k)

end GI.LogSquared.Wide.Wire.ClassPlay
end
