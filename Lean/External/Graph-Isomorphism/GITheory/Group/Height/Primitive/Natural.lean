module

public import GITheory.Group.Height.Primitive.Power

@[expose] public section

/-!
# Excluding the natural alternating action
-/

namespace GI.Height.Primitive

open Equiv

variable {T I X : Type} [Group T] [Finite T] [Group.IsPerfect T]
    [Fintype X] [DecidableEq X] {v : ℕ}

omit [Finite T] in
theorem even_range (f : T →* Perm X) : f.range ≤ alternatingGroup X := by
  rintro _ ⟨g,rfl⟩
  have he : ⊤ ≤ (alternatingGroup X).comap f := by
    rw [← Group.IsPerfect.commutator_eq_top,commutator_def]
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    rw [Subgroup.mem_comap,Perm.mem_alternatingGroup,map_commutatorElement,
      map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact mul_comm _ _
  exact he (Subgroup.mem_top g)

omit [Finite T] in
theorem natural (hv : 5 ≤ v) (e : T ≃* alternatingGroup (Fin v))
    (ρ : RightAction T X) (hf : Function.Injective ρ.toPerm) (hh : v = Nat.card X) :
    alternatingGroup X ≤ ρ.toPerm.range := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  apply le_of_eq
  symm
  apply Subgroup.eq_of_le_of_card_ge (even_range _)
  rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv]
  have ha := alternating_size hv e
  have hb := two_mul_nat_card_alternatingGroup (α := X)
  rw [Nat.card_perm,← hh] at hb
  omega

variable [Finite I] [Nonempty I] [IsSimpleGroup T]

theorem power_gap (hv : 5 ≤ v) (e : T ≃* alternatingGroup (Fin v))
    (ρ : RightAction (I → T) X) (ht : ρ.Transitive)
    (hf : Function.Injective ρ.toPerm) (hn : ¬ alternatingGroup X ≤ ρ.toPerm.range)
    (x : X) :
    v ^ 4 ≤ 2 ^ 40 * Nat.card X ^ 3 := by
  have hc := degree hv e ρ ht hf x
  by_cases h : 2 ≤ Nat.card I
  · have hl := (Nat.pow_le_pow_right (show 0 < v by omega) h).trans hc
    rw [show 4 = 2*2 from rfl,pow_mul]
    have : Nonempty X := ⟨x⟩
    exact (Nat.pow_le_pow_left hl 2).trans
      ((Nat.pow_le_pow_right Nat.card_pos (by decide : 2 ≤ 3)).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
  have hi : Nat.card I = 1 := by have := Nat.card_pos (α := I); omega
  rw [hi,pow_one] at hc
  have : Subsingleton I := Finite.card_le_one_iff_subsingleton.mp hi.le
  obtain ⟨i⟩ := ‹Nonempty I›
  let : Unique I := ⟨⟨i⟩,fun _ => Subsingleton.elim _ _⟩
  let f := MulEquiv.piUnique (fun _ : I => T)
  have : Group.IsPerfect (I → T) :=
    Group.IsPerfect.ofSurjective (f := f.symm.toMonoidHom) f.symm.surjective
  have hl : v < Nat.card X := lt_of_le_of_ne hc fun he => hn (natural hv (f.trans e) ρ hf he)
  let U := (ρ.stabilizer x).map (f.trans e).toMonoidHom
  have hu : U.index = Nat.card X := by
    refine (Subgroup.index_map_equiv _ (f.trans e)).trans ?_
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos
      ((ρ.stabilizer x).card_mul_index.trans (ht.card x))
  have he := index_gap U (by rw [Nat.card_fin]; exact hv)
    (by rw [Nat.card_fin,hu]; exact hl)
  rwa [Nat.card_fin,hu] at he

end GI.Height.Primitive

