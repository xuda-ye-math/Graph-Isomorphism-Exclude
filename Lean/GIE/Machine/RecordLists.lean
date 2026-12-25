module

public import GIE.Machine.RecordsFilter
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-! # Composing record lists without hidden input data -/

noncomputable section
namespace GIE.Wire

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.RAM.First.Quartic.LabelScheme

variable {α : Type} {Γ : Context α} {A B : α → Type}
  {f : ∀ i, A i → Bits} {l r : ∀ i, List (A i)} {g : ∀ i, B i → Bits}

theorem Records.map (h : Records Γ f l) (F : ∀ i, A i → B i)
    (hf : Word (Γ.bindFin fun i => (l i).length)
      (fun z => g z.1 (F z.1 ((l z.1).get z.2)))) :
    Records Γ g (fun i => (l i).map (F i)) := by
  let m i := ((l i).map (F i)).length
  let e := fun z : Σ i, Fin (m i) =>
    (⟨z.1,Fin.cast (List.length_map (F z.1)) z.2⟩ : Σ i, Fin (l i).length)
  apply Records.build (h.count.congr fun i => (List.length_map _).symm)
  exact (hf.pull (Δ := Γ.bindFin m) e id (fun _ _ => rfl)).congr fun z => by simp [e]

theorem Records.append (h : Records Γ f l) (k : Records Γ f r) :
    Records Γ f (fun i => l i ++ r i) := by
  obtain ⟨_,a⟩ := readNat h
  obtain ⟨_,b⟩ := readNat k
  apply ((h.count.add k.count).put.append (a.append b)).congr
  intro i
  rw [records,List.length_append,List.flatMap_append]

theorem Records.flatMap (h : Records Γ f l) (F : ∀ i, A i → List (B i))
    (hf : Records (Γ.bindFin fun i => (l i).length) (fun z => g z.1)
      (fun z => F z.1 ((l z.1).get z.2))) :
    Records Γ g (fun i => (l i).flatMap (F i)) := by
  have a := h.count.sumFin (f := fun i j => (F i ((l i).get j)).length) hf.count
  have b := Restrict.flatMap_word (l := l)
    (f := fun i x => (F i x).flatMap (frame ∘ g i)) h.count (readNat hf).2
  apply (a.put.append b).congr
  intro i
  rw [records,List.flatMap_assoc,List.length_flatMap,← Fin.sum_ofFn,List.ofFn_eq_map]
  have e := congrArg (List.map (List.length ∘ F i)) (List.map_get_finRange (l i))
  rw [List.map_map] at e
  simp only [Function.comp_def] at e
  rw [e]

end GIE.Wire
