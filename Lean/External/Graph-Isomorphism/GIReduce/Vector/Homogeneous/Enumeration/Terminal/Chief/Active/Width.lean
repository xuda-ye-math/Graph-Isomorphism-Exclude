module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Projector
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Binary

@[expose] public section

/-!
# Testing candidate widths by the first subset

The cardinality conditions make the complement perfect and put all
subsets of that size in one alternating orbit. Consequently the first
subset suffices. The two displayed linear systems test whether its
quotient map is nonzero.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.FiniteAlgebra Equiv Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (main : GI.CFSG.Factors) (i : C.activeSlots)

def firstLetters {n t : ℕ} (ht : t ≤ n) : Finset (Fin n) :=
  Finset.univ.map (Fin.castLEEmb ht)

theorem firstLetters_card {n t : ℕ} (ht : t ≤ n) : (firstLetters ht).card = t := by
  rw [firstLetters,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem firstLetters_mem {n t : ℕ} (ht : t ≤ n) (v : Fin n) :
    v ∈ firstLetters ht ↔ v.val < t := by
  rw [firstLetters,Finset.mem_map]
  constructor
  · rintro ⟨u,_,rfl⟩
    exact u.isLt
  intro h
  exact ⟨⟨v.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩

variable [Nontrivial N.V] (hi : C.needsLetters i)

theorem complement_nonzero (B : Finset (C.lettersOf i main hi))
    (hb : B.card = Nat.card (C.lettersOf i main hi) ∨ B.card + 5 ≤ Nat.card (C.lettersOf i main hi)) :
    Partial.projector N.coords.endomorphisms (C.complementKernel main i hi B) ≠ 0 ↔
      ∃ v, v ∉ Alternating.kernel (C.alternatingSlot main i hi).ρ B :=
  Partial.projector_nonzero (C.readActive i) (C.readActive_injective i) (C.readActive_mul i)
    N.coords.endomorphisms _ (C.readActive_zero i) _ (C.complementKernel_spec main i hi B hb)

theorem eligible_iff {t : ℕ} (ht : t ≤ C.letterCount i main hi) :
    (C.alternatingSlot main i hi).eligible t ↔
      (t = C.letterCount i main hi ∨ t + 5 ≤ C.letterCount i main hi) ∧
      2^t * (C.letterCount i main hi).choose t ≤ (C.activeDegree i)^32 ∧
      Partial.projector N.coords.endomorphisms
        (C.complementKernel main i hi (firstLetters ht)) ≠ 0 := by
  let S := C.alternatingSlot main i hi
  let B : Finset S.Ω := firstLetters ht
  have hc : B.card = t := firstLetters_card ht
  have hn : Nat.card S.Ω = C.letterCount i main hi := Nat.card_fin _
  have he := S.test B
  rw [hc,hn,← Alternating.proper_iff_line,finrank_pi,Fintype.card_fin] at he
  refine he.trans (and_congr_right fun h => and_congr_right fun _ => ?_)
  have hb : B.card = Nat.card S.Ω ∨ B.card + 5 ≤ Nat.card S.Ω := by
    rwa [hc,hn]
  exact (C.complement_nonzero main i hi B hb).symm

omit [Nontrivial N.V] in
theorem earlier_not_eligible {t : ℕ} (ht : t < C.chosenWidth main i hi) :
    ¬(C.alternatingSlot main i hi).eligible t := by
  classical
  exact Nat.find_min (C.alternatingSlot main i hi).exists_size ht

end GI.Vector.Affine.Frame.Chief

end
