module

public import Isomorphism.First.Enumeration.Mixed.Roster.Coded

@[expose] public section

/-!
# Visibility through filtering and prescribed image orders
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed

open Formula Image GI.RAM.Quartic.Spectral GI.RAM.First.Quartic.LabelScheme
open EvaluationRAM.Header

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {X Y : α → Type} {k : ∀ i, X i → ℕ} {l : ∀ i, List (X i)}

namespace Coded

variable {j : ∀ i, Y i → ℕ}

theorem map (f : ∀ i, X i → Y i) (hn : Num Γ (fun i => (l i).length))
    (h : Num (Γ.bindFin fun i => (l i).length)
      (fun z => j z.1 (f z.1 ((l z.1).get z.2)))) :
    Coded Γ j (fun i => (l i).map (f i)) :=
  Archive.map (f := fun i => coded ∘ j i) l f hn (number h)

theorem flatMap (f : ∀ i, X i → List (Y i)) (hn : Num Γ (fun i => (l i).length))
    (h : Coded (Γ.bindFin fun i => (l i).length) (fun z => j z.1)
      (fun z => f z.1 ((l z.1).get z.2))) :
    Coded Γ j (fun i => (l i).flatMap (f i)) :=
  Archive.flatMap (f := fun i => coded ∘ j i) l f hn h

private theorem filter_eq {U V : Type} (g : U → Option V) (k : U → ℕ) (j : V → ℕ)
    (eq : ∀ x y, g x = some y → k x = j y) (xs : List U) :
    (xs.filter fun x => (g x).isSome).map (coded ∘ k) =
      (xs.filterMap g).map (coded ∘ j) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases t : g x with
    | none => simp only [List.filter_cons,List.filterMap_cons,t,Option.isSome_none,
        Bool.false_eq_true,ite_false,ih]
    | some y => simp only [List.filter_cons,List.filterMap_cons,t,Option.isSome_some,
        ite_true,List.map_cons,Function.comp_apply,eq x y t,ih]

theorem filterMap (f : ∀ i, X i → Option (Y i)) (h : Coded Γ k l)
    (eq : ∀ i x y, f i x = some y → k i x = j i y)
    (b : Num (Γ.bindFin fun i => (l i).length)
      (fun z => bit ((f z.1 ((l z.1).get z.2)).isSome = true))) :
    Coded Γ j (fun i => (l i).filterMap (f i)) :=
  Archive.Records.congr (h.visible.filter (fun i x => (f i x).isSome) b)
    fun i => filter_eq _ _ _ (eq i) _

theorem select {p : ∀ i, X i → Prop} [∀ i, DecidablePred (p i)]
    (h : Coded Γ k l) (inj : ∀ i, Function.Injective (k i))
    (b : Num (Γ.bindFin fun i => (l i).length)
      (fun z => bit (p z.1 ((l z.1).get z.2)))) [∀ i, DecidableEq (X i)] :
    Coded Γ (fun i (x : Subtype (p i)) => k i x.val)
      (fun i => ((l i).filterMap fun x =>
        if h : p i x then some (⟨x,h⟩ : Subtype (p i)) else none).dedup) := by
  apply dedup _ (fun i => (inj i).comp Subtype.val_injective)
  apply filterMap _ h
  · intro i x y e
    split at e
    · exact congrArg (fun u : Subtype (p i) => k i u.val) (Option.some.inj e)
    contradiction
  apply b.congr
  intro z
  split
  · exact (bit_true ‹_›).trans (bit_true rfl).symm
  exact (bit_false ‹_›).trans (bit_false Bool.false_ne_true).symm

end Coded

end GI.RAM.First.Quartic.Inflation.Affine.Mixed
