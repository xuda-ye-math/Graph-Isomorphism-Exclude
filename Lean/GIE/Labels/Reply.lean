module

public import GIE.Labels.Weights
public import GIModel.FullReply
public import GITheory.Group.Sift

@[expose] public section

/-! # Boundary replies on the original points, including both groups on rejection -/

namespace GIE.Labels

open GI

variable {b : ℕ}

def Generates (X : List (Row b)) (s : List (Map b)) : Prop :=
  s.length ≤ b * b ∧ listGroup s = aut X

def Correct (X Y : List (Row b)) (z : FullReply b) : Prop :=
  (∀ f, z.1 = some f → Matches X Y f) ∧
  (z.1 = none ↔ ¬∃ f, Matches X Y f) ∧ Generates X z.2.1 ∧ Generates Y z.2.2

variable {X Y : List (Row b)} {z : FullReply b}

theorem Correct.full (h : Correct X Y z) {f : Map b} (hw : z.1 = some f) :
    {g | Matches X Y g} = RightSet (listGroup z.2.1) f ∧
    {g | Matches X Y g} = {g | f⁻¹ * g ∈ listGroup z.2.2} := by
  have hf := h.1 f hw
  rw [h.2.2.1.2, h.2.2.2.2]
  refine ⟨transporter hf, ?_⟩
  ext g
  change Matches X Y g ↔ Matches Y Y (f⁻¹ * g)
  exact ⟨fun k => hf.symm.trans k, fun k => by simpa using hf.trans k⟩

theorem differences {f : Map b} (h : Matches X Y f) (l : List (Map b))
    (all : ∀ g, g ∈ l ↔ Matches X Y g) :
    Generates X (compressGenerators (l.map (· * f⁻¹))) := by
  constructor
  · simpa only [Nat.card_fin] using compressGenerators_length
      (MonoidHom.id (Map b)) Function.injective_id (l.map (· * f⁻¹))
  · rw [listGroup_compressGenerators]
    apply le_antisymm
    · rw [listGroup, Subgroup.closure_le]
      intro g hg
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
      exact ((all u).mp hu).trans h.symm
    · intro g hg
      apply Subgroup.subset_closure
      exact List.mem_map.mpr ⟨g * f, (all _).mpr (Matches.trans hg h), mul_inv_cancel_right _ _⟩

theorem compress_self (l : List (Map b)) (all : ∀ g, g ∈ l ↔ Matches X X g) :
    Generates X (compressGenerators l) := by
  simpa using differences (Matches.refl X) l all

theorem Generates.output_length {s : List (Map b)} (h : Generates X s) :
    let B := (b+1)^2
    ((Codec.permutation b).list.put s).length ≤ B + 1 + B^2 := by
  let B := (b+1)^2
  have hl : s.length ≤ B :=
    h.1.trans (by unfold B; rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega))
  have ht : ∀ x ∈ s, ((Codec.permutation b).put x).length ≤ B := by
    intro x _
    exact (Codec.permutation_length_le x).trans (le_of_eq (by unfold B; ring))
  refine ((Codec.permutation b).list_length_le s B ht).trans ?_
  exact Nat.add_le_add (Nat.add_le_add_right hl 1)
    ((Nat.mul_le_mul_right B hl).trans (le_of_eq (pow_two B).symm))

theorem Correct.output_length (h : Correct X Y z) :
    let B := (b+1)^2
    ((Codec.fullReply b).put z).length ≤ 1 + B + 2 * (B + 1 + B^2) := by
  simp only [Codec.fullReply, Codec.pair, List.length_append]
  have m := h.2.2.1.output_length
  have n := h.2.2.2.output_length
  have k := output_length_le z.1
  dsimp only at m n
  omega

end GIE.Labels
