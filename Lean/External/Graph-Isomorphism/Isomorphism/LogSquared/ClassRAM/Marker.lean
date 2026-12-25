module

public import Isomorphism.LogSquared.ClassRAM.Test

@[expose] public section

/-! # Recovering the first qualifying marker from its ordered table -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

variable {T : α → Type} [∀ i, Group (T i)] [∀ i, DecidableEq (T i)]
    {n : α → ℕ} {f : ∀ i, T i →* Perm (n i)} {D : ∀ i, Star.Listing (T i)} {B : α → ℕ}

theorem first_eq {G : Type} [Group G] [DecidableEq G] (A : Star.Listing G) (b : ℕ)
    (h : 0 < (A.elements.filter (cheap A b)).length) :
    (A.elements.filter (cheap A b)).get ⟨0,h⟩ = marker A b := by
  unfold Star.ShortBase.marker
  rw [← List.head?_filter,List.head?_eq_getElem?,List.getElem?_eq_getElem h]
  rfl

theorem first_marker (hn : Num Γ n) (inj : ∀ i, Function.Injective (f i))
    (l : ∀ i, Star.Listing (T i))
    (w : PermList Γ (fun i => (l i).elements.map (f i))) (b : Num Γ B)
    (u : ∀ i, ShortClass.Has (T i) (B i)) :
    Scan.Table Γ (fun i => f i (marker (l i) (B i))) := by
  let r := fun i => (l i).elements
  let m := fun i => (r i).length
  let c := fun i x => (Codec.permutation (n i)).put (f i x)
  have t := Atom.Probe.entries (l := r) (f := fun i => ⇑(f i)) w hn
  have a : Archive.Visible Γ c r :=
    Archive.visible (w.count.congr fun _ => List.length_map _) t
  have test := eligible (Γ := Γ.bindFin m) (T := fun i => T i.1) (n := fun i => n i.1) (f := fun i => f i.1) (hn.liftFin m) (fun i => inj i.1)
    (fun i => l i.1) (w.liftFin m) (b.liftFin m) (fun i => (r i.1).get i.2) t
  have v := a.filter (fun i => cheap (l i) (B i)) test
  apply Word.congr (v.get (fun i => ⟨0,nonempty l B u i⟩) (Num.const _ 0))
  intro i
  exact congrArg (c i) (first_eq (l i) (B i) (nonempty l B u i))

end GI.LogSquared.Wide.Wire.ClassPlay
end
