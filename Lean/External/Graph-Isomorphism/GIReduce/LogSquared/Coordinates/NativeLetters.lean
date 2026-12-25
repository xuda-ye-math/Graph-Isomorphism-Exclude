module

public import GIReduce.LogSquared.Coordinates.NativeTable

@[expose] public section

/-!
# Alternating compression independent of the ambient degree cutoff
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)


open GI.Tables.Fixed.Recognition

/-- The elementary order test only decides when it is safe to list the factor.
Compression here covers the full range of the natural recognition routine. -/
def compress : Prop :=
  ∃ n : ℕ, 9 ≤ n ∧ Nonempty (C.movingType i ≃* alternatingGroup (Fin n))

instance decCompress : Decidable (compress C i) := Classical.propDecidable _

theorem stable (g : N.G) : compress C (C.activePerm g i) ↔ compress C i := by
  let e := C.movingAt g i _ rfl
  constructor
  · rintro ⟨n,hn,⟨f⟩⟩
    exact ⟨n,hn,⟨e.trans f⟩⟩
  · rintro ⟨n,hn,⟨f⟩⟩
    exact ⟨n,hn,⟨e.symm.trans f⟩⟩

theorem listable (main : GI.CFSG) (h : ¬compress C i) :
    ¬C.needsLetters i := by
  intro hi
  obtain ⟨n,hn,_,he⟩ := C.letterDegree i main.factors hi
  exact h ⟨n,hn,he⟩

theorem small_alt (h : ¬compress C i) (ha : GI.Simple.NaturalAlternating (C.movingType i)) :
    Cheap (C.movingType i) := by
  obtain ⟨v,hv,⟨e⟩⟩ := ha
  have ht : v ≤ 8 := by
    by_contra! he
    exact h ⟨v,he,⟨e⟩⟩
  intro k hk
  rw [Nat.card_congr e.toEquiv]
  apply le_trans (alternatingGroup (Fin v)).card_le_card_group
  rw [Nat.card_perm,Nat.card_fin]
  exact (Nat.factorial_le ht).trans ((by decide : Nat.factorial 8 ≤ 2^16).trans
    ((Nat.pow_le_pow_left hk.two_le _).trans (Nat.pow_le_pow_right
      (by have := hk.two_le; omega) ((by decide : 16 ≤ 2*248^2).trans (le_max_left _ _)))))

variable [DecidableEq P] (hi : compress C i)

def presentation : Presentation (Fintype.card P) d (C.upperSection i) (C.movingType i) where
  domain := N.numberedDomain.restrict _
  project := C.upperRead i
  onto := C.upperRead_onto i
  gens := C.upperGenerators i
  generated := C.upperGenerators_top i
  short := C.upperGenerators_length i
  low := C.upperLow i
  kernel := C.upperLow_eq i
  short_low := C.upperLow_length i
  order := Nat.card (C.upperRead i).range
  exact_order := (C.moving_card i).symm
  model := by
    obtain ⟨v,hv,⟨e⟩⟩ := hi
    exact ⟨v,hv,GI.Simple.alt_degree_le (by omega) e (C.moving_embeds i),⟨e⟩⟩

def sample :=
  let y := presentation C i hi
  y.sample y.search.hit

abbrev letters :=
  letI := C.factorEq i
  Fin (sample C i hi).points.length

def model : C.movingType i ≃* alternatingGroup (letters C i hi) :=
  letI := C.factorEq i
  (sample C i hi).recognize

theorem seven : 7 ≤ Nat.card (letters C i hi) := by
  let _ := C.factorEq i
  unfold letters
  rw [Nat.card_fin]
  exact (by decide : 7 ≤ 9).trans (sample C i hi).size.1

end Native
end

end GI.LogSquared.Coordinates

