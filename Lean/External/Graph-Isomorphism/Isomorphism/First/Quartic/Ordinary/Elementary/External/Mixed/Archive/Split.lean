module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Flatten

@[expose] public section

/-!
# Matching child answers to the computed lengths of the outgoing blocks
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

open Formula Image Replay

universe u

variable {X : Type u} {α : Type} {Γ : Context α} {f g : X → Bits}
    {xs : α → List (List X)}

abbrev Index (xs : α → List (List X)) := Σ a, Fin (xs a).length

def prior (xs : α → List (List X)) (z : Index xs) := (xs z.1).take z.2.val

def after (xs : α → List (List X)) (z : Index xs) := (xs z.1).drop (z.2.val+1)

theorem split_at (z : Index xs) :
    (xs z.1).flatten = (prior xs z).flatten ++ (chunk xs z ++ (after xs z).flatten) := by
  rw [prior,chunk,after,← List.flatten_cons,List.cons_get_drop_succ,
    ← List.flatten_append,List.take_append_drop]

theorem Records.prefixes
    (h : Records (Γ.bindFin (fun i => (xs i).length)) f (chunk xs)) :
    Records (Γ.bindFin (fun i => (xs i).length)) f (fun z => (prior xs z).flatten) := by
  let Δ := Γ.bindFin (fun i => (xs i).length)
  have eq (z : Index xs) : (prior xs z).length = z.2.val := by
    rw [prior,List.length_take,min_eq_left z.2.isLt.le]
  have hn : Num Δ (fun z => (prior xs z).length) :=
    (Num.finIndex _ _).congr fun z => (eq z).symm
  apply Records.flatten hn
  let e : Index (prior xs) → Index xs := fun b =>
    ⟨b.1.1,⟨b.2.val,lt_trans (b.2.isLt.trans_eq (eq b.1)) b.1.2.isLt⟩⟩
  let k : (Γ.bindFin (fun i => (xs i).length)).Key →
      (Δ.bindFin (fun z => (prior xs z).length)).Key := Option.map some
  have he : ∀ a i, (Δ.bindFin (fun z => (prior xs z).length)).val (k a) i =
      (Γ.bindFin (fun i => (xs i).length)).val a (e i) := by
    intro a i
    cases a <;> rfl
  apply (h.pull e k he).congr
  intro b
  simp only [chunk,prior,e,List.get_eq_getElem,List.getElem_take]

theorem Records.split (h : Records Γ g (fun i => (xs i).flatten))
    (sizes : Records (Γ.bindFin (fun i => (xs i).length)) f (chunk xs)) :
    Records (Γ.bindFin (fun i => (xs i).length)) g (chunk xs) :=
  (h.liftFin _).slice _ _ _ split_at sizes.prefixes.count sizes.count
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

