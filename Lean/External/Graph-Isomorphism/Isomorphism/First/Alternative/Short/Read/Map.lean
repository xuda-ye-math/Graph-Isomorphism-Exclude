module

public import Isomorphism.First.Alternative.Short.Read.Result
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Reading projections in the original list index

For a list of projected generators the external index still ranges over
the source list. Both levels of the row formula can use that index, even
when two projections erase different coordinates.
-/

namespace GI.RAM.ShortRead

open Formula

variable {α β : Type} {Γ : Context α} {Δ : Context β} {s q : α → ℕ}

theorem Row.pull {r : ∀ a, Faithful.Row (s a) (q a)} (h : Row Γ r)
    (e : β → α) (ι : Γ.Key → Δ.Key) (he : ∀ i b, Δ.val (ι i) b = Γ.val i (e b)) :
    Row Δ (fun b => r (e b)) := by
  refine ⟨Word.pull h.outer e ι he, ?_⟩
  let j := fun z : Σ b, Fin (q (e b)) => (⟨e z.1, z.2⟩ : Σ a, Fin (q a))
  refine Word.pull h.base j (Option.map ι) ?_
  rintro (_ | i) z
  · rfl
  · exact he i z.1

variable {A : α → Type} {l : ∀ a, List (A a)}

theorem Rows.mapped {f : ∀ a, A a → Faithful.Row (s a) (q a)}
    {z : ∀ a, Faithful.Row (s a) (q a)} (h : Rows Γ (fun a => ((l a).map (f a), z a))) :
    Row (Γ.bindFin (fun a => (l a).length)) (fun x => f x.1 ((l x.1).get x.2)) := by
  let n := fun a => (l a).length
  let j := fun x : Σ a, Fin (n a) =>
    (⟨x.1, x.2.cast (List.length_map (f x.1)).symm⟩ : Σ a, Fin ((l a).map (f a)).length)
  have hr := h.entries.pull (Δ := Γ.bindFin n) j id (fun _ _ => rfl)
  simpa only [j, List.get_eq_getElem, List.getElem_map, Fin.val_cast] using hr

theorem mapped {f : ∀ a, A a → Faithful.Perm (s a)}
    (hs : Num Γ s) (h : First.Image.PermList Γ (fun a => (l a).map (f a))) :
    First.Scan.Table (Γ.bindFin (fun a => (l a).length))
      (fun z => f z.1 ((l z.1).get z.2)) :=
  First.Atom.Probe.entries (l := l) (f := f) h hs

end GI.RAM.ShortRead
