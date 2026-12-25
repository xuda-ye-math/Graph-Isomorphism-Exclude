module

public import Isomorphism.First.Enumeration.Mixed.Roster.Filter

@[expose] public section

/-!
# The first listed word with a prescribed partial reading
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed

open Formula Image GI.RAM.Quartic.Spectral GI.RAM.First.Quartic.LabelScheme
open EvaluationRAM.Header

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {X Y : α → Type} {k : ∀ i, X i → ℕ} {l : ∀ i, List (X i)}

namespace FirstToken

variable {S T : Type} (xs : List S) (f : S → Option T) (t : Option T)
    (hit : t ∈ xs.map f)

include hit in
theorem exists_index : ∃ k : ℕ, ∃ h : k < xs.length, f (xs.get ⟨k,h⟩) = t := by
  obtain ⟨s,hs,he⟩ := List.mem_map.mp hit
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hs
  exact ⟨_,i.isLt,he⟩

open scoped Classical in
def index : Fin xs.length :=
  ⟨Nat.find (exists_index xs f t hit),(Nat.find_spec (exists_index xs f t hit)).choose⟩

theorem read : f (xs.get (index xs f t hit)) = t := by
  classical
  exact (Nat.find_spec (exists_index xs f t hit)).choose_spec

theorem earlier (j : Fin xs.length) (h : j.val < (index xs f t hit).val) :
    f (xs.get j) ≠ t := by
  classical
  intro eq
  exact Nat.find_min (exists_index xs f t hit) h ⟨j.isLt,eq⟩

theorem find {f : ∀ i, X i → Option (Y i)} {t : ∀ i, Option (Y i)}
    (hit : ∀ i, t i ∈ (l i).map (f i))
    (hn : Num Γ (fun i => (l i).length))
    (test : Num (Γ.bindFin fun i => (l i).length)
      (fun z => bit (f z.1 ((l z.1).get z.2) = t z.1))) :
    Num Γ (fun i => (index (l i) (f i) (t i) (hit i)).val) :=
  firstFin (p := fun i j => f i ((l i).get j) = t i)
    hn test (fun i => index (l i) (f i) (t i) (hit i))
    (fun _ => read _ _ _ _) (fun _ => earlier _ _ _ _)

structure Catalog (X Y : Type) where
  words : List X
  token : X → Option Y
  full : ∀ y, y ∈ words.filterMap token

namespace Catalog

variable (D : Catalog S T)

theorem present (y : T) : some y ∈ D.words.map D.token :=
  List.mem_map.mpr (List.mem_filterMap.mp (D.full y))

def first (y : T) := index D.words D.token (some y) (D.present y)

def key (y : T) := (D.first y).val

def representative (y : T) := D.words.get (D.first y)

theorem representative_read (y : T) : D.token (D.representative y) = some y :=
  read _ _ _ _

theorem injective : Function.Injective D.key := by
  intro a b e
  have eq : D.first a = D.first b := Fin.ext e
  apply Option.some.inj
  rw [← D.representative_read a,← D.representative_read b,representative,representative,eq]

theorem occurs (x : S) : D.token x ∈ D.words.map D.token ∨ D.token x = none := by
  cases e : D.token x with
  | none => exact Or.inr rfl
  | some y => exact Or.inl (D.present y)

end Catalog
end FirstToken

end GI.RAM.First.Quartic.Inflation.Affine.Mixed
