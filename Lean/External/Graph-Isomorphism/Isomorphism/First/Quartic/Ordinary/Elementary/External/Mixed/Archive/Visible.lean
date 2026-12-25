module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Range

@[expose] public section

/-!
# Lists with a displayed word for each element
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

open Formula Image Replay

universe u

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {X : α → Type u} {f : ∀ i, X i → Bits} {l s : ∀ i, List (X i)}

def Visible (Γ : Context α) (f : ∀ i, X i → Bits) (l : ∀ i, List (X i)) :=
  Records Γ id (fun i => (l i).map (f i))

theorem visible (n : Num Γ (fun i => (l i).length))
    (h : Word (Γ.bindFin (fun i => (l i).length))
      (fun z => f z.1 ((l z.1).get z.2))) : Visible Γ f l := by
  apply encode
  · exact n.congr fun _ => (List.length_map _).symm
  apply (Word.tabulateFin n (f := fun i j => wrap (f i ((l i).get j))) (wrapping h)).congr
  intro i
  change (List.ofFn (fun j : Fin (l i).length => wrap (f i ((l i)[j.val])))).flatten = _
  rw [List.ofFn_getElem_eq_map (l i) (fun x => wrap (f i x)),List.flatMap_map,List.flatMap_def]
  rfl

namespace Visible

variable (h : Visible Γ f l)
include h

theorem congr (e : ∀ i, l i = s i) : Visible Γ f s := funext e ▸ h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Visible Δ (fun i => f (e i)) (fun i => l (e i)) :=
  Records.pull h e k he

theorem reindex (e : β → α) :
    Visible (Γ.reindex e) (fun i => f (e i)) (fun i => l (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem liftFin (n : α → ℕ) :
    Visible (Γ.bindFin n) (fun z => f z.1) (fun z => l z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem count : Num Γ (fun i => (l i).length) :=
  (Records.count h).congr fun _ => List.length_map _

theorem get (j : ∀ i, Fin (l i).length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => f i ((l i).get (j i))) := by
  apply Records.read h hj (fun i => f i ((l i).get (j i)))
    (fun i => ((l i).drop ((j i).val+1)).map (f i))
  intro i
  rw [← List.map_drop,← List.cons_get_drop_succ,List.map_cons]

theorem entries : Word (Γ.bindFin (fun i => (l i).length))
    (fun z => f z.1 ((l z.1).get z.2)) :=
  (h.liftFin (fun i => (l i).length)).get Sigma.snd (Num.finIndex Γ _)

end Visible
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive

