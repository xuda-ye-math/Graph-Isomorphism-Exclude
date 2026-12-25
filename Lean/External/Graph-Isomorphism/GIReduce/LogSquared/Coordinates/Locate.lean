module

public import GIReduce.LogSquared.Coordinates.Matching

@[expose] public section

/-!
# Locating the unique target label by a bounded row scan
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

namespace LineTable

variable {W : Type} [AddCommGroup W] [Module E W]
    (A : LineTable E V) (B : LineTable E W) (e : V ≃ₗ[E] W)

variable [DecidableEq E]

def locate (i : A.Index) : Option B.Index :=
  (List.finRange B.forms.length).find? (A.test B e i)

variable {A B e}

theorem located (h : A.Compatible B e) (i : A.Index) :
    (A.locate B e i).isSome = true := by
  obtain ⟨j,hj⟩ := h i
  rw [locate]
  cases he : (List.finRange B.forms.length).find? (A.test B e i) with
  | some j => rfl
  | none => exact False.elim (List.find?_eq_none.mp he j (List.mem_finRange _)
      (test_iff.mpr hj))

def move (h : A.Compatible B e) (i : A.Index) : B.Index :=
  (A.locate B e i).get (located h i)

theorem move_eq (h : A.Compatible B e) (i : A.Index) :
    A.locate B e i = some (move h i) :=
  (Option.some_get (located h i)).symm

theorem move_sends (h : A.Compatible B e) (i : A.Index) :
    A.Sends B e i (move h i) :=
  test_iff.mp (List.find?_some (p := A.test B e i) (move_eq h i))

theorem locate_iff (h : A.Compatible B e) (i : A.Index) (j : B.Index) :
    A.locate B e i = some j ↔ A.Sends B e i j := by
  rw [move_eq h i,Option.some.injEq]
  exact ⟨fun he => he ▸ move_sends h i,fun hj => (move_sends h i).unique hj⟩

end LineTable

end GI.LogSquared.Coordinates

