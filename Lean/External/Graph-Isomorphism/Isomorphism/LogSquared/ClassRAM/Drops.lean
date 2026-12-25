module

public import Isomorphism.LogSquared.ClassRAM.Change

@[expose] public section

/-! # Computing every strictness bit on the original listing -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

variable {T : α → Type} [∀ i, Group (T i)] [∀ i, DecidableEq (T i)]
    {n : α → ℕ} {f : ∀ i, T i →* Perm (n i)} {D : ∀ i, Star.Listing (T i)} {B : α → ℕ}

theorem all_entries (hn : Num Γ n) (inj : ∀ i, Function.Injective (f i))
    (l : ∀ i, Star.Listing (T i)) (w : PermList Γ (fun i => (l i).elements.map (f i)))
    (x : ∀ i, T i) (hx : Scan.Table Γ (fun i => f i (x i)))
    (k : α → ℕ) (hk : Num Γ k) (le : ∀ i, k i ≤ (l i).elements.length) :
    Num (Γ.bindFin fun i => (l i).elements.length)
      (fun i => bit ((l i.1).elements.get i.2 ∈ (endpoint (l i.1) (x i.1) (k i.1)).group)) := by
  let r := fun i => (l i).elements
  let m := fun i => (r i).length
  have a := Atom.Probe.entries (l := r) (f := fun i => ⇑(f i)) w hn
  exact stabilizer (Γ := Γ.bindFin m) (T := fun i => T i.1) (f := fun i => f i.1)
    (hn.liftFin m) (fun i => inj i.1) (fun i => l i.1) (w.liftFin m)
    (fun i => x i.1) (Word.liftFin hx m) (fun i => k i.1) (hk.liftFin m)
    (fun i => le i.1) (fun i => (r i.1).get i.2) a

theorem changed_endpoint (l : ∀ i, Star.Listing (T i)) (x : ∀ i, T i)
    (j : ∀ i, Fin (points (x i) (l i)).length)
    (hn : Num Γ (fun i => (l i).elements.length))
    (lo : Num (Γ.bindFin fun i => (l i).elements.length)
      (fun i => bit ((l i.1).elements.get i.2 ∈ (endpoint (l i.1) (x i.1) (j i.1).val).group)))
    (hi : Num (Γ.bindFin fun i => (l i).elements.length)
      (fun i => bit ((l i.1).elements.get i.2 ∈ (endpoint (l i.1) (x i.1) ((j i.1).val+1)).group))) :
    Num Γ (fun i => bit (changes (l i) (action (x i)) (points (x i) (l i)) (j i) = true)) :=
  changed (T := T) (Y := fun i => conjugatesOf (x i))
    l (fun i => action (x i)) (fun i => points (x i) (l i)) j hn lo hi

theorem changes_at (hn : Num Γ n) (inj : ∀ i, Function.Injective (f i))
    (l : ∀ i, Star.Listing (T i)) (w : PermList Γ (fun i => (l i).elements.map (f i)))
    (x : ∀ i, T i) (hx : Scan.Table Γ (fun i => f i (x i)))
    (j : ∀ i, Fin (points (x i) (l i)).length) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit (changes (l i) (action (x i)) (points (x i) (l i)) (j i) = true)) := by
  let r := fun i => (l i).elements
  have b (i : α) : (j i).val < (r i).length := by
    simpa only [points,List.length_map,r] using (j i).isLt
  exact changed_endpoint l x j
    (w.count.congr fun _ => List.length_map _)
    (all_entries hn inj l w x hx (fun i => (j i).val) hj (fun i => (b i).le))
    (all_entries hn inj l w x hx (fun i => (j i).val+1) (hj.add (Num.const _ 1)) b)

end GI.LogSquared.Wide.Wire.ClassPlay
end
