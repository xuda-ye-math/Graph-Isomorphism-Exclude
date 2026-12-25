module

public import GITheory.FPT.Classification
public import GITheory.FPT.Vector
public import GITheory.Vector.Source.Atoms.Branch
public import GITheory.Group.Height.Outer.Order.Vector.Classified
public import GIReduce.Bound.Ordinary.Elementary.AdaptiveScale

@[expose] public section

/-!
# Atom restrictions at the adaptive vector scale

The adaptive degree is used for the large-slot comparison. Its square
exceeds the binary log of the dimension, so the same branch count works
at every dimension. Nonalternating local groups use the padded bound
on the original simple automorphism group.
-/

namespace GI.Vector.Source.Atoms

open Equiv GI.Faithful.Ordinary.Elementary.Completion.Ticket

variable {d m : ℕ}

theorem adaptive_log_fifth (d m : ℕ) : Nat.log 2 m ≤ (adaptive d m).d ^ 5 := by
  have h := adaptive_log d m
  have hp : 0 < (adaptive d m).d := Nat.pos_of_ne_zero fun e => by
    rw [e,zero_pow (by decide)] at h
    exact (Nat.succ_pos _).not_ge h
  exact (Nat.le_succ _).trans (h.trans (Nat.pow_le_pow_right hp (by decide)))

section Compressed

variable {Ω T : Type} [DecidableEq Ω] [Fintype Ω] [Group T]
    (B : Fin 4 → Finset Ω) (J : Subgroup (Perm Ω))

theorem formal_section (e : T ≃* alternatingGroup Ω) (h : 7 ≤ Nat.card Ω) :
    IsSection (MulAut T) (formal B J) :=
  (section_aut B J h).along_injective (MulAut.congr e.symm).toMonoidHom
    (MulAut.congr e.symm).injective

theorem adaptive_small (h : 2 ^ (letters B).card ≤ (adaptive d m).d + 2) :
    Nat.card (formal B J) ≤ 2 ^ (100000 * (adaptive d m).r ^ 2) :=
  small_bound B J h

theorem adaptive_small_clog (h : 2 ^ (letters B).card ≤ (adaptive d m).d + 2) :
    Nat.clog 2 (Nat.card (formal B J)) ≤ 100000 * (adaptive d m).r ^ 2 :=
  Nat.clog_le_of_le_pow (adaptive_small B J h)

end Compressed

section Uncompressed

variable {T L : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] [Group L]
    (main : GI.CFSG.Factors) (hd : EmbedsSym d T)
    (ha : ¬ Simple.NaturalAlternating T)

include main hd ha

theorem adaptive_uncompressed_clog (m : ℕ) (hL : IsSection (MulAut T) L) :
    Nat.clog 2 (Nat.card L) ≤ 100000 * (adaptive d m).r ^ 2 := by
  obtain ⟨K,f,hf⟩ := hL
  have h₁ := (Nat.card_le_card_of_surjective f hf).trans K.card_le_card_group
  have h₂ := main.vector_aut_clog_all (s := Scales.mk d) hd ha
  exact (Nat.clog_mono_right _ h₁).trans
    (h₂.trans ((Nat.mul_le_mul_right _ (by decide : 17408 ≤ 100000)).trans
      (adaptive_limit d m)))

theorem adaptive_uncompressed (m : ℕ) (hL : IsSection (MulAut T) L) :
    Nat.card L ≤ 2 ^ (100000 * (adaptive d m).r ^ 2) :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (adaptive_uncompressed_clog main hd ha m hL))

end Uncompressed

section Family

variable {H I : Type} [Group H] [Fintype I] {Ω : I → Type} [∀ i, DecidableEq (Ω i)]
    [∀ i, Fintype (Ω i)] (B : ∀ i, Fin 4 → Finset (Ω i))
    (J : ∀ i, Subgroup (Perm (Ω i))) (f : H →* Perm I)
    (p : ∀ i, f.ker →* formal (B i) (J i))

theorem adaptive_branch {h : I → ℕ} (hl : 2 ^ Fintype.card I ≤ m ^ 2)
    (hlarge : ∀ i, (adaptive d m).d+2 < 2 ^ (letters (B i)).card)
    (hb : ∀ i j, 2 ^ (B i j).card ≤ h i ^ 32) (hh : ∏ i, h i ≤ m) :
    (branch B J f p).index ≤ m ^ 838 :=
  branch_fee B J f p hl hlarge hb hh (adaptive_log_fifth d m)

end Family
end GI.Vector.Source.Atoms
