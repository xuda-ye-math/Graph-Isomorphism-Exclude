module

public import GIModel.Lengths
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

/-!
# Exact graph replies with two generating lists

The optional witness is the first field. Both list headers are mandatory
on either branch, and the generated subgroups must contain every symmetry.
-/

namespace GI

abbrev FullReply (n : ℕ) :=
  Option (Equiv.Perm (Fin n)) ×
    List (Equiv.Perm (Fin n)) × List (Equiv.Perm (Fin n))

def Codec.fullReply (n : ℕ) : Codec (FullReply n) :=
  (Codec.answer n).pair
    ((Codec.permutation n).list.pair (Codec.permutation n).list)

def GeneratesAut {n : ℕ} (G : SimpleGraph (Fin n))
    (l : List (Equiv.Perm (Fin n))) : Prop :=
  l.length ≤ (n + 1)^2 ∧
    ∀ σ : Equiv.Perm (Fin n),
      σ ∈ Subgroup.closure {g | g ∈ l} ↔
        ∀ i j, G.Adj i j ↔ G.Adj (σ i) (σ j)

def FullCorrect {n : ℕ} (G H : SimpleGraph (Fin n)) (z : FullReply n) : Prop :=
  Correct G H z.1 ∧ GeneratesAut G z.2.1 ∧ GeneratesAut H z.2.2

def FullAnswers {n : ℕ} (p : RAM.Program) (G H : SimpleGraph (Fin n))
    (input : Bits) (limit : ℕ) : Prop :=
  ∃ z : FullReply n, FullCorrect G H z ∧
    RAM.RunsIn p input ((Codec.fullReply n).put z) limit

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {z : FullReply n}

theorem fullAnswers_iff {p : RAM.Program} {w : Bits} {t : ℕ} :
    FullAnswers p G H w t ↔
      ∃ out ans, RAM.RunsIn p w out t ∧
        (Codec.fullReply n).decode out = some ans ∧ FullCorrect G H ans := by
  simp only [Codec.decode_iff]
  constructor
  · rintro ⟨ans, h, run⟩
    exact ⟨_, ans, run, rfl, h⟩
  · rintro ⟨_, ans, run, rfl, h⟩
    exact ⟨ans, h, run⟩

theorem fullReply_no_suffix (x y : FullReply n) (tail : Bits)
    (h : (Codec.fullReply n).decode ((Codec.fullReply n).put x ++ tail) = some y) :
    x = y ∧ tail = [] := by
  rw [Codec.decode_iff] at h
  have e := (Codec.fullReply n).read_put x tail
  rw [h, ← List.append_nil ((Codec.fullReply n).put y), Codec.read_put] at e
  exact (Option.some.inj e).symm |> Prod.mk.inj

theorem GeneratesAut.length_bound {l : List (Equiv.Perm (Fin n))}
    (h : GeneratesAut G l) :
    let B := (n+1)^2
    ((Codec.permutation n).list.put l).length ≤ B + 1 + B^2 := by
  let B := (n+1)^2
  have hl : l.length ≤ B := h.1
  have ht : ∀ x ∈ l, ((Codec.permutation n).put x).length ≤ B := by
    intro x _
    exact (Codec.permutation_length_le x).trans (le_of_eq (by unfold B; ring))
  refine ((Codec.permutation n).list_length_le l B ht).trans ?_
  exact Nat.add_le_add (Nat.add_le_add_right hl 1)
    ((Nat.mul_le_mul_right B hl).trans (le_of_eq (pow_two B).symm))

theorem FullCorrect.length_bound (h : FullCorrect G H z) :
    let B := (n+1)^2
    ((Codec.fullReply n).put z).length ≤ 1 + B + 2 * (B + 1 + B^2) := by
  simp only [Codec.fullReply, Codec.pair, List.length_append]
  have h₁ := output_length_le z.1
  have h₂ := h.2.1.length_bound
  have h₃ := h.2.2.length_bound
  dsimp only at h₂ h₃
  omega

theorem GeneratesAut.empty (G : SimpleGraph (Fin 0)) : GeneratesAut G [] := by
  refine ⟨by simp, fun σ => ⟨fun _ i => Fin.elim0 i, fun _ => ?_⟩⟩
  rw [Subsingleton.elim σ 1]
  exact Subgroup.one_mem _

theorem fullReply_zero (G H : SimpleGraph (Fin 0)) :
    FullCorrect G H (some (Equiv.refl _), [], []) ∧
    (Codec.fullReply 0).put (some (Equiv.refl _), [], []) = [true,false,false,false] :=
  ⟨⟨fun i => Fin.elim0 i, GeneratesAut.empty G, GeneratesAut.empty H⟩, rfl⟩

end GI
