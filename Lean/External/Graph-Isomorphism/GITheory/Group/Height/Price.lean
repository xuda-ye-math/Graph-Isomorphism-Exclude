module

public import GITheory.Group.Height.GiantPrice

@[expose] public section

/-!
# Prices on simple groups

The mathematical definition uses the isomorphism type to select the
alternating branch. The actual numerical prices only need a recognized
letter degree or the binary order length.
-/

noncomputable section

namespace GI.Height

universe u

def letterDegrees (T : Type u) [Group T] : Set ℕ :=
  {m | 5 ≤ m ∧ Nonempty (T ≃* alternatingGroup (Fin m))}

def letters (T : Type u) [Group T] := sInf (letterDegrees T)

def rawPrice (T : Type u) [Group T] :=
  if 5 ≤ letters T then Alternating.raw (letters T) else cap (Nat.log 2 (Nat.card T))

def price (T : Type u) [Group T] := multiplier * rawPrice T

def TypeI (T : Type u) [Group T] : Prop :=
  if 5 ≤ letters T then Alternating.TypeI (letters T) else Nat.log 2 (Nat.card T) < cutoff

variable {T S : Type u} [Group T] [Group S] {m : ℕ}

theorem letters_congr (e : T ≃* S) : letters T = letters S := by
  apply congrArg sInf
  ext m
  exact ⟨fun ⟨h,⟨f⟩⟩ => ⟨h,⟨e.symm.trans f⟩⟩,
    fun ⟨h,⟨f⟩⟩ => ⟨h,⟨e.trans f⟩⟩⟩

theorem letters_mem (h : 5 ≤ letters T) : letters T ∈ letterDegrees T := by
  rcases Set.eq_empty_or_nonempty (letterDegrees T) with he|he
  · rw [letters,he,Nat.sInf_empty] at h
    omega
  exact Nat.sInf_mem he

theorem letters_eq (hm : 5 ≤ m) (e : T ≃* alternatingGroup (Fin m)) : letters T = m := by
  have hu : m ∈ letterDegrees T := ⟨hm,⟨e⟩⟩
  obtain ⟨hn,⟨f⟩⟩ := Nat.sInf_mem (s := letterDegrees T) ⟨m,hu⟩
  change 5 ≤ letters T at hn
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : Nontrivial (Fin (letters T)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  change T ≃* alternatingGroup (Fin (letters T)) at f
  have he := congrArg (2 * ·) (Nat.card_congr (f.symm.trans e).toEquiv)
  rw [two_mul_nat_card_alternatingGroup,two_mul_nat_card_alternatingGroup,
    Nat.card_perm,Nat.card_perm,Nat.card_fin,Nat.card_fin] at he
  exact le_antisymm (Nat.sInf_le hu)
    (not_lt.mp (mt (Nat.factorial_lt (by omega : 0 < letters T)).mpr he.not_lt))

theorem price_congr (e : T ≃* S) : price T = price S := by
  rw [price,price,rawPrice,rawPrice,letters_congr e,Nat.card_congr e.toEquiv]

theorem typeI_congr (e : T ≃* S) : TypeI T ↔ TypeI S := by
  rw [TypeI,TypeI,letters_congr e,Nat.card_congr e.toEquiv]

theorem price_alt (hm : 5 ≤ m) (e : T ≃* alternatingGroup (Fin m)) :
    price T = Alternating.price m := by
  rw [price,rawPrice,letters_eq hm e,ite_eq_left hm]
  rfl

theorem typeI_alt (hm : 5 ≤ m) (e : T ≃* alternatingGroup (Fin m)) :
    TypeI T ↔ Alternating.TypeI m := by
  rw [TypeI,letters_eq hm e,ite_eq_left hm]

variable [Finite T] [IsSimpleGroup T]

theorem mass_other (h : ¬ 5 ≤ letters T) : mass T = volume T := by
  rw [mass.simple,volume.simple]
  rcases basic_cases T with he|⟨n,hn,⟨e⟩,_⟩
  · exact he
  exact (h ((letters_eq hn e).symm ▸ hn)).elim

theorem price_other (h : ¬ 5 ≤ letters T) :
    price T = multiplier * cap (volume T) := by
  rw [price,rawPrice,ite_eq_right h,volume.simple]

theorem typeI_other (h : ¬ 5 ≤ letters T) : TypeI T ↔ volume T < cutoff := by
  rw [TypeI,ite_eq_right h,volume.simple]

theorem price_le_mass (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] :
    price T ≤ multiplier * mass T := by
  by_cases h : 5 ≤ letters T
  · obtain ⟨_,⟨e⟩⟩ := letters_mem h
    rw [price_alt h e,Alternating.mass_eq h e]
    exact Nat.mul_le_mul_left _ (Alternating.raw_le_mass _)
  rw [price_other h,mass_other h]
  exact Nat.mul_le_mul_left _ (cap.le _)

theorem price_le_cap (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] :
    price T ≤ multiplier * cap (volume T) := by
  by_cases h : 5 ≤ letters T
  · obtain ⟨_,⟨e⟩⟩ := letters_mem h
    rw [price_alt h e,Alternating.volume_eq h e]
    exact Nat.mul_le_mul_left _ (cap.alternating h)
  exact (price_other h).le

theorem price_eq (ht : TypeI T) : price T = multiplier * mass T := by
  by_cases h : 5 ≤ letters T
  · obtain ⟨_,⟨e⟩⟩ := letters_mem h
    rw [price_alt h e,Alternating.mass_eq h e,Alternating.price,
      Alternating.raw_eq ((typeI_alt h e).mp ht)]
  have hsmall : volume T < cutoff := (typeI_other h).mp ht
  rw [price_other h,mass_other h,cap.small (hsmall.le.trans cutoff_le_slope)]

theorem price_pos (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] :
    0 < price T := by
  by_cases h : 5 ≤ letters T
  · obtain ⟨_,⟨e⟩⟩ := letters_mem h
    rw [price_alt h e]
    exact Nat.mul_pos (by decide) (Alternating.positive h)
  rw [price_other h]
  exact Nat.mul_pos (by decide) (cap.positive (volume.pos T))

end GI.Height

