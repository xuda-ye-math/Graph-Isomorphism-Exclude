module

public import GITheory.LogSquared.Models.FilterTable

@[expose] public section

/-!
# General and special linear tables from a list of field elements
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq F] {m : ℕ}

def asUnit (M : Matrix I I F) : Option (GL I F) :=
  if h : M.det ≠ 0 then some (GeneralLinearGroup.mkOfDetNeZero M h) else none

theorem asUnit_ok (g : GL I F) : asUnit g.val = some g := by
  unfold asUnit
  split
  · exact congrArg some (Units.ext rfl)
  · exact (‹¬ _› (GeneralLinearGroup.det_ne_zero g)).elim

def ambient (s : CoverTable F) (e : Fin m ≃ I) : CoverTable (GL I F) :=
  gather ((arrays s.rows m).map (Matrix.reindex e e)) asUnit (fun g => by
    obtain ⟨A,hA⟩ := (Matrix.reindex e e).surjective g.val
    exact ⟨g.val,List.mem_map.mpr ⟨A,arrays_all s.all _ _,hA⟩,asUnit_ok g⟩)

def asSpecial (M : Matrix (Fin m) (Fin m) F) : Option SL(m,F) :=
  if h : M.det = 1 then some ⟨M,h⟩ else none

def special (s : CoverTable F) (m : ℕ) : CoverTable SL(m,F) :=
  gather (arrays s.rows m) asSpecial (fun g => by
    refine ⟨g.val,arrays_all s.all _ _,?_⟩
    unfold asSpecial
    split
    · rfl
    · exact (‹¬ _› g.property).elim)

omit [DecidableEq F] in
theorem gl_size [Finite F] (w : CoverTable (GL I F)) :
    w.rows.length ≤ Nat.card F ^ (Nat.card I * Nat.card I) := by
  rw [w.length,← Matrix.card_matrix]
  exact Nat.card_le_card_of_injective (fun g : GL I F => g.val) Units.val_injective

omit [DecidableEq F] in
theorem sl_size [Finite F] (w : CoverTable SL(m,F)) :
    w.rows.length ≤ Nat.card F ^ (m*m) := by
  have h := Nat.card_le_card_of_injective (fun g : SL(m,F) => g.val) Subtype.val_injective
  rw [Matrix.card_matrix,Nat.card_fin] at h
  rw [w.length]
  exact h

end GI.LogSquared.Models

