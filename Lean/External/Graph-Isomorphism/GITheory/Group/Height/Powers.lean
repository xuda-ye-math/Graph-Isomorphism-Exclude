module

public import GITheory.Group.Height.Peak

@[expose] public section

/-!
# The two order statistics of a simple power

Each coordinate contributes to the additive length, while the price
of a power is the price of a single factor.
-/

namespace GI.Height

universe u

theorem power_bounds (T : Type u) [Group T] [Finite T] (ι : Type u) [Finite ι] :
    volume (ι → T) = Nat.card ι * volume T ∧ peak (ι → T) ≤ peak T := by
  let P (I : Type u) : Prop := ∀ [Finite I],
    volume (I → T) = Nat.card I * volume T ∧ peak (I → T) ≤ peak T
  suffices P ι from this
  apply Finite.induction_empty_option
  · intro I J e hi _
    have : Finite I := Finite.of_equiv J e.symm
    let f := MulEquiv.arrowCongr e (MulEquiv.refl T)
    rw [← volume.congr f,← peak.congr f,← Nat.card_congr e]
    exact hi
  · intro _
    rw [volume.zero,peak.zero]
    simp
  intro I _ ih _
  let f : (Option I → T) ≃* T × (I → T) :=
    { (Equiv.piOptionEquivProd (β := fun _ : Option I => T)) with map_mul' := fun _ _ => rfl }
  have he : Nat.card (Option I) = Nat.card I + 1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Nat.card_eq_fintype_card]
  rw [volume.congr f,volume.prod,peak.congr f,peak.prod,he,ih.1,Nat.succ_mul]
  exact ⟨add_comm _ _,max_le le_rfl ih.2⟩

theorem volume.power {G T ι : Type u} [Group G] [Finite G] [Group T] [Finite T] [Finite ι]
    (e : G ≃* (ι → T)) : volume G = Nat.card ι * volume T :=
  (congr e).trans (power_bounds T ι).1

theorem peak.power {G T ι : Type u} [Group G] [Finite G] [Group T] [Finite T]
    [Finite ι] [Nonempty ι] (e : G ≃* (ι → T)) : peak G = peak T := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [congr e]
  exact le_antisymm (power_bounds T ι).2
    (image (Pi.evalMonoidHom (fun _ => T) i) (fun t => ⟨fun _ => t,rfl⟩))

end GI.Height


