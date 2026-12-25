module

public import Isomorphism.First.Enumeration.Mixed.Roster.First

@[expose] public section

/-!
# Computing the quotient roster by visible token comparisons
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed

open Formula Image GI.RAM.Quartic.Spectral GI.RAM.First.Quartic.LabelScheme
open EvaluationRAM.Header

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {X Y : α → Type} {k : ∀ i, X i → ℕ} {l : ∀ i, List (X i)}


namespace FirstToken.Catalog

variable {S T : Type}

open scoped Classical in
def indexOf (D : Catalog S T) (t : Option T) :=
  if h : t ∈ D.words.map D.token then (index D.words D.token t h).val else 0

theorem indexOf_eq (D : Catalog S T) (t : Option T) (h : t ∈ D.words.map D.token) :
    D.indexOf t = (index D.words D.token t h).val := dite_eq_left h

theorem key_eq (D : Catalog S T) (x : S) (y : T) (e : D.token x = some y) :
    D.indexOf (D.token x) = D.key y := by
  rw [e,D.indexOf_eq _ (D.present y)]
  rfl

variable (D : ∀ i, Catalog (X i) (Y i))

abbrev wordList := fun i => (D i).words

theorem input (hn : Num Γ (fun i => (D i).words.length))
    (same : Num ((Γ.bindFin fun i => (D i).words.length).bindFin
      fun i => (D i.1).words.length) (fun a =>
        bit ((D a.1.1).token ((D a.1.1).words.get a.2) =
          (D a.1.1).token ((D a.1.1).words.get a.1.2)))) :
    Coded Γ (fun i x => (D i).indexOf ((D i).token x)) (wordList D) := by
  let n := fun i => (D i).words.length
  let t := fun a : Σ i, Fin (n i) => (D a.1).token ((D a.1).words.get a.2)
  have hit : ∀ a, t a ∈ (D a.1).words.map (D a.1).token :=
    fun a => List.mem_map_of_mem (List.get_mem _ _)
  apply Coded.make hn
  apply (find (l := fun a => (D a.1).words) (f := fun a => (D a.1).token)
    (t := t) hit (hn.liftFin n) same).congr
  exact fun a => ((D a.1).indexOf_eq (t a) (hit a)).symm

theorem roster (hn : Num Γ (fun i => (D i).words.length))
    (valid : Num (Γ.bindFin fun i => (D i).words.length)
      (fun a => bit (((D a.1).token ((D a.1).words.get a.2)).isSome = true)))
    (same : Num ((Γ.bindFin fun i => (D i).words.length).bindFin
      fun i => (D i.1).words.length) (fun a =>
        bit ((D a.1.1).token ((D a.1.1).words.get a.2) =
          (D a.1.1).token ((D a.1.1).words.get a.1.2)))) :
    Coded Γ (fun i => (D i).key)
      (fun i => (D i).words.filterMap (D i).token) :=
  Coded.filterMap (fun i => (D i).token) (input D hn same)
    (fun i => (D i).key_eq) valid

theorem value {y : ∀ i, Y i} (x : ∀ i, X i) (ok : ∀ i, (D i).token (x i) = some (y i))
    (hn : Num Γ (fun i => (D i).words.length))
    (test : Num (Γ.bindFin fun i => (D i).words.length)
      (fun a => bit ((D a.1).token ((D a.1).words.get a.2) = (D a.1).token (x a.1)))) :
    Num Γ (fun i => (D i).key (y i)) :=
  find (l := wordList D) (f := fun i => (D i).token) (t := fun i => some (y i))
    (fun i => (D i).present _) hn (test.congr fun _ => by rw [ok])

end FirstToken.Catalog

end GI.RAM.First.Quartic.Inflation.Affine.Mixed
