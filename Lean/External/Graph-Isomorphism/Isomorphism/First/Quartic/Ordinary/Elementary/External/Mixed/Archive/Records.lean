module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Replay.Peek

@[expose] public section

/-!
# Records indexed by their occurrence in the parent list
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

open Formula Image Replay

universe u

variable {X : Type u} {α β : Type} {Γ : Context α} {Δ : Context β}

def Records (Γ : Context α) (f : X → Bits) (xs : α → List X) :=
  Word Γ (fun i => receipts ((xs i).map f))

variable {f : X → Bits} {xs ys : α → List X} {n : α → ℕ}

theorem none (Γ : Context α) (f : X → Bits) : Records Γ f (fun _ => []) :=
  Word.const _ (receipts [])

theorem single {x : α → X} (h : Word Γ (fun i => f (x i))) :
    Records Γ f (fun i => [x i]) := by
  apply (tag 1 (wrapping h)).congr
  intro i
  simp [receipts]

namespace Records

variable (h : Records Γ f xs)
include h

theorem congr (e : ∀ i, xs i = ys i) : Records Γ f ys := funext e ▸ h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ z i, Δ.val (k z) i = Γ.val z (e i)) :
    Records Δ f (fun i => xs (e i)) :=
  Word.pull h e k he

theorem reindex (e : β → α) : Records (Γ.reindex e) f (fun i => xs (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (n : α → ℕ) : Records (Γ.bindFin n) f (fun i => xs i.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem count : Num Γ (fun i => (xs i).length) :=
  (Word.headField h).congr fun i => by rw [receipts,field_zero,List.length_map]

theorem data : Word Γ (fun i => (xs i).flatMap (fun x => wrap (f x))) :=
  (payload h).congr fun i => by rw [receipts,body_tag,List.flatMap_map]

theorem read (hn : Num Γ n) (x : α → X) (ys : α → List X)
    (cut : ∀ i, (xs i).drop (n i) = x i :: ys i) : Word Γ (fun i => f (x i)) :=
  receipt _ h hn _ (fun i => (ys i).map f) (fun i => by rw [← List.map_drop,cut,List.map_cons])

theorem append (g : Records Γ f ys) : Records Γ f (fun i => xs i ++ ys i) := by
  apply ((h.count.add g.count).put.append (h.data.append g.data)).congr
  intro i
  simp only [receipts,List.length_map,List.length_append,List.flatMap_map,List.flatMap_append]

end Records
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

