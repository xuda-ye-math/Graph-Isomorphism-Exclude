module

public import GIE.Boundary.Merge
public import GIE.Labels.Port

@[expose] public section

/-! # A single reference child for each class in the comparison pool -/

noncomputable section
namespace GIE.Lists

open GI GI.FiniteAlgebra.Transport GI.RAM.First.Quartic.Inflation GIE.Labels GIE.Machine GIE.Closure

variable {m b : ℕ}

/-- The pool can include unoccupied positions. The laws apply only to occupied ones. -/
structure Index (m b : ℕ) where
  used : Fin m → Prop
  data : Fin m → Fin m → Candidate.Result b

namespace Index

variable (T : Index m b)

def arrows (i j : Fin m) := answers (T.data i j)

structure Law : Prop where
  id : ∀ i, T.used i → 1 ∈ T.arrows i i
  inv : ∀ {i j}, T.used i → T.used j → ∀ {g}, g ∈ T.arrows i j → g⁻¹ ∈ T.arrows j i
  mul : ∀ {i j k}, T.used i → T.used j → T.used k →
    ∀ {g h}, g ∈ T.arrows i j → h ∈ T.arrows j k → g*h ∈ T.arrows i k

def hit (i k : Fin m) := i = k ∨ T.used k ∧ T.data k i ≠ none

theorem exists_hit (i : Fin m) : ∃ k, T.hit i k := ⟨i,.inl rfl⟩

def ref (i : Fin m) := Machine.first (T.exists_hit i)

def row (i : Fin m) (a : ℕ) : Row b where
  color := Codec.nat.put (T.ref i).val
  generators := Solvable.generators (T.data (T.ref i) i)
  rep := Solvable.representative (T.data (T.ref i) i)
  weight := a

theorem inhabited (i j : Fin m) : T.data i j ≠ none ↔ (T.arrows i j).Nonempty := by
  unfold arrows
  cases T.data i j with
  | none => exact iff_of_false (fun h => h rfl) (fun ⟨_,h⟩ => h.elim)
  | some z => exact iff_of_true (Option.some_ne_none _) ⟨z.rep,mem_rightSet_self ..⟩

namespace Law

variable {T} (h : T.Law) {i j k : Fin m} {g : Maps b}
include h

theorem reaches (a : T.used i) : T.hit i k ↔ T.used k ∧ (T.arrows k i).Nonempty := by
  rw [hit,T.inhabited]
  exact or_iff_right_of_imp fun e => e ▸ ⟨a,1,h.id i a⟩

theorem same (a : T.used i) (c : T.used j) (z : g ∈ T.arrows i j) :
    T.ref i = T.ref j := by
  suffices T.hit i = T.hit j from by unfold ref; congr 1
  funext k
  apply propext
  rw [h.reaches a,h.reaches c]
  apply and_congr_right
  intro u
  exact ⟨fun ⟨_,e⟩ => ⟨_,h.mul u a c e z⟩,fun ⟨_,e⟩ => ⟨_,h.mul u c a e (h.inv a c z)⟩⟩

theorem picked (a : T.used i) : T.used (T.ref i) ∧ (T.arrows (T.ref i) i).Nonempty :=
  (h.reaches a).mp (first_hit (T.exists_hit i))

theorem key (a : T.used i) (w : ℕ) :
    (T.row i w).key = (Codec.nat.put (T.ref i).val,T.arrows (T.ref i) i) := by
  have e := (T.inhabited _ _).mpr (h.picked a).2
  unfold arrows row
  cases z : T.data (T.ref i) i with
  | none => contradiction
  | some z => rfl

end Law
end Index

end GIE.Lists
