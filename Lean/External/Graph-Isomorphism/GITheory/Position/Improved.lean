module

public import GITheory.Position.Series
public import GITheory.Position.Special

@[expose] public section

/-!
# Uniform integer weights for all nonabelian composition steps

At every node one may either pay for every position or give a special
alternating action and pay for five children. In either case the actual
weight is truncated at the support threshold.
-/

noncomputable section
namespace GI.Position.Forest

universe u v

variable {S : Type u} {X : Type v} {ι : Type*} [Group S] {D : Slots S X}
    (F : Forest D ι) (R : LocalAction D) (w : ι → ℕ)

def Allows : Prop :=
  ∀ i, (F.region i).card ≤ w i ∨
    ∃ N : Special R (F.obs i) (F.region i), 5 * N.d ≤ w i

variable [Fintype X] [Fintype ι] [Finite S]

theorem five_admissible (t : ℕ) (hw : F.Allows R w) :
    F.Admissible (fun i => min t (w i)) t Subgroup.IsSubnormal := by
  classical
  intro B hB T gT hs hp p L hk
  obtain ⟨V,hv,hne,hf⟩ := exists_five.{u,v} (T := T)
  apply F.weight_of_escape L hk (L.part_perfect V) (L.part_le V) (L.part_escapes V hne) w
  intro i hi
  rcases hw i with h | ⟨N,h⟩
  · exact (Finset.card_le_card Finset.inter_subset_right).trans h
  · exact (N.five L hB (F.read_mark L hi) hf).trans h

theorem five_bound (t : ℕ) (hw : F.Allows R w) (c : CompositionChain (S ⧸ D.kernel t)) :
    c.beta ^ t ≤ ∏ i, (F.obs i).size ⊤ ^ min t (w i) :=
  F.series_bound _ (F.five_admissible R w t hw) c

end GI.Position.Forest
