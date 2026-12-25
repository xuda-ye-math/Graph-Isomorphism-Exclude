module

public import GITheory.Group.LinearRoot.Torus

@[expose] public section

/-!
# Three generators and a degree bound for the rank-two linear groups

A diagonal generator and the two unit transvections determine every
homomorphism from SL₂ over a finite field. This gives an elementary
polynomial outer-order estimate for every projective special linear
group of dimension two.
-/

namespace GI.LinearRoot

open Matrix
open scoped MatrixGroups

variable {F T : Type*} [Field F] [Finite F] [Group T]

theorem e : (0 : Fin 2) ≠ 1 := by decide
local notation "x" => SpecialLinearGroup.transvection e (1 : F)
local notation "y" => SpecialLinearGroup.transvection e.symm (1 : F)

/-- The two opposite transvections and one diagonal element generate. -/
theorem rank_two (H : Subgroup SL(2,F)) {c : Fˣ}
    (hc : ∀ z : Fˣ, z ∈ Submonoid.powers c) (hx : x ∈ H) (hy : y ∈ H)
    (hd : diag e c ∈ H) (g : SL(2,F)) : g ∈ H := by
  apply SL2.transvection_induction (fun a => a ∈ H) _ (fun _ _ => H.mul_mem) g
  intro i j hij a
  have hd' : diag e.symm c ∈ H := by
    rw [diag_swap e,map_inv]
    exact H.inv_mem hd
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact all_coeff e H hx hc hd a
  · exact all_coeff e.symm H hy hc hd' a
  · exact (hij rfl).elim

theorem three_images [Finite T] (p : SL(2,F) →* T) (hp : Function.Surjective p) :
    Nat.card (MulAut T) ≤ Nat.card T ^ 3 := by
  obtain ⟨c,hc⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  let f : MulAut T → T × T × T := fun s => (s (p x),s (p y),s (p (diag e c)))
  have hi : Function.Injective f := by
    intro s t he
    have hx := congrArg Prod.fst he
    have hy := congrArg (fun z => z.2.1) he
    have hd := congrArg (fun z => z.2.2) he
    let H := (s.toMonoidHom.comp p).eqLocus (t.toMonoidHom.comp p)
    ext z
    obtain ⟨g,rfl⟩ := hp z
    exact rank_two H hc hx hy hd g
  have h := Nat.card_le_card_of_injective f hi
  rwa [Nat.card_prod,Nat.card_prod,← pow_two,← pow_succ'] at h

theorem order_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : SpecialLinearGroup ι F →* T) (hp : Function.Surjective p) :
    Nat.card T ≤ Nat.card F ^ (Nat.card ι * Nat.card ι) := by
  have hs := Nat.card_le_card_of_injective _
    (SpecialLinearGroup.coeMonoidHom_injective (ι := ι) (R := F))
  rw [Matrix.card_matrix] at hs
  exact (Nat.card_le_card_of_surjective _ hp).trans hs

theorem rank_two_outer {d : ℕ} [Finite T] [Nontrivial T]
    (h : EmbedsSym d T) (w : PSL(2,F) ≃* T) :
    Nat.card (Simple.Outer T) ≤ d ^ 24 := by
  let p := w.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center SL(2,F)))
  have hp : Function.Surjective p := w.surjective.comp (QuotientGroup.mk'_surjective _)
  have hq := h.field_size
    ((PowerScalars.projective (Fin 2) F).map w.toMonoidHom w.injective) (by decide)
  have ht := order_upper p hp
  rw [Nat.card_fin] at ht
  have ho := Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (Simple.inner T))
  rw [show 24 = 8 * 3 by decide,pow_mul]
  refine ho.trans ((three_images p hp).trans (Nat.pow_le_pow_left (ht.trans ?_) 3))
  have he : Nat.card F ≤ d ^ 2 := hq.trans (by
    rw [pow_two]
    exact Nat.mul_le_mul_right d h.two_le)
  exact (Nat.pow_le_pow_left he 4).trans (by rw [← pow_mul])

end GI.LinearRoot
