module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Split

@[expose] public section

/-!
# Tabulating a block of queries for each job in an ordered list
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

open Formula Image Replay

universe u

universe v

variable {X : Type u} {α : Type} {Γ : Context α} {f g : X → Bits}
    {K : α → Type v} (xs : ∀ i, List (K i)) (p : ∀ i, K i → List X)

abbrev items := fun z : Σ i, Fin (xs i).length => p z.1 ((xs z.1).get z.2)

def groups := fun i => (xs i).map (p i)

abbrev outer (xs : ∀ i, List (K i)) := Σ i, Fin (xs i).length

theorem grouping (h : Records (Γ.bindFin (fun i => (xs i).length)) f (items xs p)) :
    Records (Γ.bindFin (fun i => (groups xs p i).length)) f (chunk (groups xs p)) := by
  let e : Index (groups xs p) → outer xs := fun z =>
    ⟨z.1,⟨z.2.val,by simpa [groups] using z.2.isLt⟩⟩
  have he : ∀ k z, (Γ.bindFin (fun i => (groups xs p i).length)).val k z =
      (Γ.bindFin (fun i => (xs i).length)).val k (e z) := by
    intro k z
    cases k <;> rfl
  apply (h.pull (Δ := Γ.bindFin (fun i => (groups xs p i).length)) e id he).congr
  intro z
  simp only [items,chunk,groups,e,List.get_eq_getElem,List.getElem_map]

theorem join (hn : Num Γ (fun i => (xs i).length))
    (h : Records (Γ.bindFin (fun i => (xs i).length)) f (items xs p)) :
    Records Γ f (fun i => (xs i).flatMap (p i)) := by
  have hk : Num Γ (fun i => (groups xs p i).length) :=
    hn.congr fun i => (List.length_map (f := p i)).symm
  exact (Records.flatten hk (grouping xs p h)).congr fun _ => List.flatMap_def.symm

theorem each (sizes : Records (Γ.bindFin (fun i => (xs i).length)) f (items xs p))
    (h : Records Γ g (fun i => (xs i).flatMap (p i))) :
    Records (Γ.bindFin (fun i => (xs i).length)) g (items xs p) := by
  have a : Records Γ g (fun i => (groups xs p i).flatten) :=
    h.congr fun _ => List.flatMap_def
  have b := a.split (grouping xs p sizes)
  let e : outer xs → Index (groups xs p) := fun z =>
    ⟨z.1,⟨z.2.val,by simp [groups]⟩⟩
  have he : ∀ k z, (Γ.bindFin (fun i => (xs i).length)).val k z =
      (Γ.bindFin (fun i => (groups xs p i).length)).val k (e z) := by
    intro k z
    cases k <;> rfl
  apply (b.pull (Δ := Γ.bindFin (fun i => (xs i).length)) e id he).congr
  intro z
  simp only [items,chunk,groups,e,List.get_eq_getElem,List.getElem_map]

theorem slot {n : α → ℕ} {z : (Σ i, Fin (n i)) → List X}
    (h : Records (Γ.bindFin n) f z) (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Records Γ f (fun i => z ⟨i,j i⟩) := by
  apply ((hj.add (Num.const Γ 1)).ones).letWord
  apply Word.pull h (fun i => ⟨i,j i⟩) id
  intro k i
  cases k <;> rfl
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

