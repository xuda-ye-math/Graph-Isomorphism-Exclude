module

public import GITheory.Group.LinearRoot.Cycle

@[expose] public section

/-!
# A shift and four transvections suffice in every dimension

The number of generators does not depend on the field or dimension.
Only the shift incurs an unrestricted image in the automorphism count.
-/

namespace GI.LinearRoot

open Matrix

variable {F ι : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq ι]

local notation "u" => SpecialLinearGroup.transvection

theorem five_generate [Nontrivial ι] (H : Subgroup (SpecialLinearGroup ι F))
    {c : Fˣ} (hc : ∀ a, a ∈ Submonoid.powers c)
    {p : Equiv.Perm ι} {g : SpecialLinearGroup ι F} (hg : Realizes g p)
    (hcy : p.IsCycle) (hs : ∀ i, p i ≠ i) {i : ι} (h : i ≠ p i)
    (hm : g ∈ H) (hx : u h (1 : F) ∈ H) (hy : u h.symm (-1 : F) ∈ H)
    (hx' : u h (c : F) ∈ H) (hy' : u h.symm (-(c : F)⁻¹) ∈ H)
    (a : SpecialLinearGroup ι F) : a ∈ H := by
  have h1 : swapRoot h (1 : Fˣ) ∈ H := by
    simpa [swapRoot] using H.mul_mem (H.mul_mem hx hy) hx
  have hc' : swapRoot h c ∈ H := H.mul_mem (H.mul_mem hx' hy') hx'
  have hd : diag h c ∈ H := (H.mul_mem_cancel_right h1).mp (by
    rw [diag_swapRoot]
    exact hc')
  have hf : Full H i (p i) := fun _ => all_coeff h H hx hc hd
  exact generate H (hf.cycle hg hm hcy hs) a

/-- To bound automorphisms of a quotient it suffices to bound the
possible images of individual transvections in it. -/
theorem count {T : Type*} [Group T] [Finite T] {n : ℕ}
    (π : SpecialLinearGroup (Fin (n+2)) F →* T) (hπ : Function.Surjective π)
    (S : Set T) (hS : ∀ (i j : Fin (n+2)) (h : i ≠ j) (a : F) (e : MulAut T),
      e (π (u h a)) ∈ S) :
    Nat.card (MulAut T) ≤ Nat.card T * S.ncard ^ 4 := by
  obtain ⟨c,hc⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  obtain ⟨g,hg⟩ := realize F (finRotate (n+2))
  let i : Fin (n+2) := 0
  have h := (rotate_ne i).symm
  let f (e : MulAut T) : T × S × S × S × S :=
    (e (π g),⟨_,hS _ _ h 1 e⟩,⟨_,hS _ _ h.symm (-1) e⟩,
      ⟨_,hS _ _ h (c : F) e⟩,⟨_,hS _ _ h.symm (-(c : F)⁻¹) e⟩)
  have hi : Function.Injective f := by
    intro e e' he
    let H := (e.toMonoidHom.comp π).eqLocus (e'.toMonoidHom.comp π)
    ext t
    obtain ⟨a,rfl⟩ := hπ t
    exact five_generate H hc hg isCycle_finRotate rotate_ne h
      (congrArg Prod.fst he)
      (congrArg (fun z : T × S × S × S × S => z.2.1.val) he)
      (congrArg (fun z : T × S × S × S × S => z.2.2.1.val) he)
      (congrArg (fun z : T × S × S × S × S => z.2.2.2.1.val) he)
      (congrArg (fun z : T × S × S × S × S => z.2.2.2.2.val) he) a
  have hn := Nat.card_le_card_of_injective f hi
  simpa only [Nat.card_prod,Nat.card_coe_set_eq,show S.ncard ^ 4 =
    S.ncard * (S.ncard * (S.ncard * S.ncard)) by ring] using hn

end GI.LinearRoot
