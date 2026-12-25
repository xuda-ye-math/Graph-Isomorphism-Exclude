module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images

@[expose] public section

/-!
# Arrays of indexed variable-length records
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

open Formula Image Replay

universe u

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {X : Type u} {f : X → Bits} {xs : ∀ i, Fin (n i) → X}

theorem array (hn : Num Γ n)
    (h : Word (Γ.bindFin n) (fun z => f (xs z.1 z.2))) :
    Records Γ f (fun i => List.ofFn (xs i)) := by
  have t := combine (Γ := Γ) (n := n) (f := f) (fun i j => [xs i j])
    (single (Γ := Γ.bindFin n) (f := f) (x := fun z => xs z.1 z.2) h) hn
  apply t.congr
  intro i
  rw [List.ofFn_eq_map,full]
  induction List.finRange (n i) with
  | nil => rfl
  | cons j l ih => rw [List.flatMap_cons,List.map_cons,ih]; rfl

theorem Records.index (h : Records Γ f (fun i => List.ofFn (xs i)))
    (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => f (xs i (j i))) := by
  apply h.read hj (fun i => xs i (j i)) (fun i => (List.ofFn (xs i)).drop ((j i).val+1))
  intro i
  have k : (j i).val < (List.ofFn (xs i)).length := by rw [List.length_ofFn]; exact (j i).isLt
  have e := List.cons_get_drop_succ (l := List.ofFn (xs i)) (n := ⟨(j i).val,k⟩)
  simpa only [List.get_eq_getElem,List.getElem_ofFn] using e.symm

theorem Records.all (h : Records Γ f (fun i => List.ofFn (xs i))) :
    Word (Γ.bindFin n) (fun z => f (xs z.1 z.2)) :=
  Records.index (Γ := Γ.bindFin n) (f := f) (n := fun z => n z.1) (xs := fun z => xs z.1)
    (h.liftFin n) Sigma.snd (Num.finIndex Γ n)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

