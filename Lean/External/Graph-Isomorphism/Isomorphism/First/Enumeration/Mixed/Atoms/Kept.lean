module

public import Isomorphism.First.Enumeration.Mixed.Atoms.Symbol
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.PositionRoster
public import Isomorphism.First.Enumeration.Mixed.Roster.Filter

@[expose] public section

/-!
# Letters retained in a nonempty atom of size at least five
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms

open Formula Image GI.RAM.First.Quartic.LabelScheme GI.Vector.Source.Atoms

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {n : α → ℕ} {B : ∀ i, Fin 4 → Finset (Fin (n i))}


section

variable {m : ℕ} (A : Fin 4 → Finset (Fin m))

theorem keep_eq (x : Fin m) (y : RetainedLetters A) :
    keepLetter A x = some y ↔ x = y.2.val := by
  constructor
  · unfold keepLetter
    split
    · dsimp only
      split
      · intro e
        exact congrArg (fun p : RetainedLetters A => p.2.val) (Option.some.inj e)
      intro e
      contradiction
    intro e
    contradiction
  exact fun e => e.symm ▸ keepLetter_some A y

theorem kept (x : Fin m) :
    (keepLetter A x).isSome = true ↔
      ∃ c : Color, pattern A x = c.val ∧ 5 ≤ Fintype.card (Atom A c) := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨y,e⟩
    exact ⟨y.1.val,(congrArg (pattern A) ((keep_eq _ _ _).mp e)).trans y.2.property,y.1.property⟩
  rintro ⟨c,h,lc⟩
  exact ⟨⟨⟨c,lc⟩,x,h⟩,(keep_eq _ _ _).mpr rfl⟩

theorem unique (x y : RetainedLetters A) (e : x.2.val = y.2.val) : x = y :=
  Option.some.inj ((keepLetter_some A x).symm.trans ((keep_eq _ _ _).mpr e))

end

namespace Table

variable (h : Table Γ B)
include h

theorem keep (x : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => bit ((keepLetter (B i) (x i)).isSome = true)) := by
  have g := allConstants (p := fun i c =>
    ¬ (pattern (B i) (x i) = c.val ∧ 5 ≤ Fintype.card (Atom (B i) c)))
    (fun c => bit_not (bit_and (h.color x hx c.val) (h.large c)))
  exact (bit_not g).congr fun _ => by rw [kept,not_forall]; simp only [not_not]

theorem surviving (k : ∀ i, Fin (n i) → ℕ)
    (v : Num (Γ.bindFin n) (fun a => k a.1 a.2)) :
    Coded Γ (fun i (y : RetainedLetters (B i)) => k i y.2.val)
      (fun i => (List.finRange (n i)).filterMap (keepLetter (B i))) := by
  let l := fun i => List.finRange (n i)
  let m := fun i => (l i).length
  have hn : Num Γ m := h.size.congr fun _ => List.length_finRange.symm
  let x := fun a : Σ i, Fin (m i) => (l a.1).get a.2
  have hx : Num (Γ.bindFin m) (fun a => (x a).val) :=
    (Num.finIndex Γ m).congr fun a => by simp only [x,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast]
  have hk : Coded Γ k l := Coded.make hn (v.pull (fun a => ⟨a.1,x a⟩) id (by
    rintro (_|_) a
    · exact congrArg ones (by simp only [x,l,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast])
    rfl))
  exact Coded.filterMap (fun i => keepLetter (B i)) hk
    (fun i x y e => congrArg (k i) ((keep_eq _ x y).mp e)) ((h.liftFin m).keep x hx)

end Table

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms
