module

public import GIMachine.Quartic.Affine.Nonunit.Candidate

@[expose] public section

/-!
# Bounded iteration to a self-centralizing subalgebra

The recursive growth algorithm admits a forward iteration with an
absorbing state at stabilization. Every intermediate roster has at most
as many rows as the number of completed iterations.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination
open GI.FiniteAlgebra.Nonunit (grow candidate roster terminal)

section

variable {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    (b : Basis (Fin n) (ZMod p) A)

theorem grow_next (m : ℕ) (s : List A) :
    grow b (m + 1) s = (candidate b (grow b m s)).toList ++ grow b m s := by
  induction m generalizing s with
  | zero =>
    rw [grow,grow]
    cases candidate b s <;> rfl
  | succ m ih =>
    conv => lhs; rw [grow]
    conv => rhs; rw [grow]
    cases he : candidate b s with
    | none => simp only [he,Option.toList_none,List.nil_append]
    | some x => exact ih _

theorem grow_size (m : ℕ) : (grow b m []).length ≤ m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [grow_next,List.length_append]
    cases candidate b (grow b m []) <;> simp only [Option.toList_none,Option.toList_some,
      List.length_nil,List.length_cons] <;> omega

end

namespace Visible

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ a, Fact (p a).Prime]
    {A : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    {b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a)}
    (h : Visible Γ b)
include h

set_option maxHeartbeats 600000 in
theorem grown :
    Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests (roster (b a))) := by
  let cs := fun a => (Coordinates.fromBasis (b a)).tests
  let state := fun a i => rows (cs a) (grow (b a) i [])
  let Δ := (Γ.bindFin n).adjoin (fun z => state z.1 z.2.val)
  have hs : Word Γ (fun a => state a 0) := Elimination.empty cs
  have hn : Word Δ (fun z => state z.1 (z.2.val + 1)) := by
    have h' := h.weaken (Δ := Δ) (e := Sigma.fst) ⟨some ∘ some,fun _ _ => rfl⟩
    have he := h'.extend (fun z => grow (b z.1) z.2.val []) (Word.input Δ none)
    exact he.congr fun z => congrArg (rows (cs z.1)) (grow_next (b z.1) z.2.val []).symm
  apply Word.iterateFin (v := state) hs h.size hn (capacity_num h.prime h.size h.width)
  intro a i hi
  have hl := (grow_size (b a) i).trans hi
  exact (rows_length (cs a) (grow (b a) i [])).trans
    (Nat.add_le_add (Nat.add_le_add_right hl _) (Nat.mul_le_mul_right _ hl))

theorem terminal_basis : Visible Γ (fun a => GI.FiniteAlgebra.Nonunit.basis (b a)) :=
  h.centralBasis (t := fun a => (roster (b a)).length) (fun a => (roster (b a)).get)
    (h.grown.congr fun _ => by rw [List.map_get_finRange])

theorem terminal_images :
    Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      ((Coordinates.fromBasis (GI.FiniteAlgebra.Nonunit.basis (b a))).gens.map
        (terminal (b a)).val)) := by
  have ht := h.centralRows (t := fun a => (roster (b a)).length) (fun a => (roster (b a)).get)
    (h.grown.congr fun _ => by rw [List.map_get_finRange])
  exact ht.congr fun a => congrArg (rows (Coordinates.fromBasis (b a)).tests)
    (central_images (b a) (roster (b a)).get).symm

end Visible
end GI.RAM.Quartic.Nonunit
