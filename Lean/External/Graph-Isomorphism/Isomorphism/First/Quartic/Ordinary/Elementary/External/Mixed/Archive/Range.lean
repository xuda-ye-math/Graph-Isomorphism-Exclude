module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Jobs

@[expose] public section

/-!
# Reading any numbered block without changing the surrounding order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

open Formula Image Replay

universe u

variable {X : Type u} {α : Type} {Γ : Context α} {f g : X → Bits}
    {n : α → ℕ} (p : ∀ i, Fin (n i) → List X)

def full : α → List X := fun i => (List.finRange (n i)).flatMap (p i)

variable (h : Records (Γ.bindFin n) f (fun z => p z.1 z.2))
include h

private theorem castFin :
    Records (Γ.bindFin (fun i => (List.finRange (n i)).length))
      f (items (fun i => List.finRange (n i)) p) := by
  let Δ := Γ.bindFin (fun i => (List.finRange (n i)).length)
  let e : outer (fun i => List.finRange (n i)) → Σ i, Fin (n i) :=
    fun z => ⟨z.1,(List.finRange _).get z.2⟩
  apply h.pull (Δ := Δ) e id
  intro k i
  cases k with
  | none =>
    change ones (i.2.val+1) = ones (((List.finRange (n i.1)).get i.2).val+1)
    simp
  | some => rfl

theorem combine (hn : Num Γ n) : Records Γ f (full p) :=
  join _ p (hn.congr fun _ => List.length_finRange.symm) (castFin p h)

theorem divide (r : Records Γ g (full p)) :
    Records (Γ.bindFin n) g (fun z => p z.1 z.2) := by
  have v := each _ p (castFin p h) r
  let e : (Σ i, Fin (n i)) → outer (fun i => List.finRange (n i)) :=
    fun z => ⟨z.1,⟨z.2.val,by simp⟩⟩
  apply (v.pull (Δ := Γ.bindFin n) e id (by intro k i; cases k <;> rfl)).congr
  intro z
  simp [items,e]

theorem divide_at (r : Records Γ g (full p))
    (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Records Γ g (fun i => p i (j i)) :=
  slot (divide p h r) j hj
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

