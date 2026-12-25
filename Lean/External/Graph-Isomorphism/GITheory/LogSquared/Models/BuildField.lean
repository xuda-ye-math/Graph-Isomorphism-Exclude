module

public import GITheory.LogSquared.Models.FieldWitness

@[expose] public section

/-!
# A deterministic field structure computed from its size
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open Module

namespace PowerCode

variable {p a : ℕ} [Fact p.Prime] [NeZero a]

def choose (p a : ℕ) [Fact p.Prime] [NeZero a] : Word p a :=
  ((words p a).find? testField).getD 0

theorem choose_valid (p a : ℕ) [Fact p.Prime] [NeZero a] : Valid (choose p a) := by
  unfold choose
  cases he : (words p a).find? testField with
  | none =>
    obtain ⟨x,hx⟩ := valid_exists p a
    exact (List.find?_eq_none.mp he x (words_all x) ((testField_iff _).mpr hx)).elim
  | some x => exact (testField_iff x).mp (List.find?_some he)

/-- Arithmetic on coordinate vectors uses the selected companion column. -/
@[instance_reducible] def fieldOf {c : Word p a} (h : Valid c) : Field (Word p a) :=
  let _ : Mul (Word p a) := ⟨product c⟩
  let _ : One (Word p a) := ⟨unitVector 0⟩
  let _ : Inv (Word p a) := ⟨reciprocal c⟩
  Field.ofMinimalAxioms _ add_assoc zero_add neg_add_cancel h.assoc h.comm h.identity
    h.cancel (show reciprocal c 0 = 0 by simp [reciprocal]) h.distrib
    ⟨unitVector 0, 0, fun he => by
      have he' := congrFun he (0 : Fin a)
      simp [unitVector] at he'⟩

/-- Store the entire search result before reading individual coordinates. -/
@[noinline] def selected (p a : ℕ) [Fact p.Prime] [NeZero a] : Vector (ZMod p) a :=
  Vector.ofFn (choose p a)

theorem selected_valid (p a : ℕ) [Fact p.Prime] [NeZero a] : Valid (selected p a).get := by
  have he : (selected p a).get = choose p a := by
    funext i
    simp [selected, Vector.get]
    rfl
  rw [he]
  exact choose_valid p a

@[noinline, instance_reducible] def fromColumn (c : Vector (ZMod p) a) (h : Valid c.get) :
    Field (Word p a) := fieldOf h

@[instance_reducible] def build (p a : ℕ) [Fact p.Prime] [NeZero a] : Field (Word p a) :=
  fromColumn (selected p a) (selected_valid p a)

def elements (p a : ℕ) [Fact p.Prime] : CoverTable (Word p a) :=
  ⟨(words p a).dedup,fun x => List.mem_dedup.mpr (words_all x),List.nodup_dedup _⟩

theorem size (p a : ℕ) [Fact p.Prime] : Nat.card (Word p a) = p^a := by
  rw [Word,Nat.card_fun,Nat.card_fin,Nat.card_zmod]

end PowerCode

end GI.LogSquared.Models

