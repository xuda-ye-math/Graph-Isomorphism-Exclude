module

public import GITheory.Group.Symplectic.Transvection

@[expose] public section

/-!
# Size and generators of central quotients of the extension plane

Every central quotient retains the full additive root of SL₂.
In the simple case three generators of SL₂ and a single rank-one
transvection generate the quotient.
-/

namespace GI

open Matrix
open scoped MatrixGroups

variable {F E T G : Type*} [Field F] [Field E] [Group T] [Group G]

theorem LinearRoot.generators [Finite E] :
    ∃ s : List SL(2,E), listGroup s = ⊤ ∧ s.length = 3 := by
  let h : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨c,hc⟩ := IsCyclic.exists_monoid_generator (α := Eˣ)
  let s := [SpecialLinearGroup.transvection h (1 : E),
    SpecialLinearGroup.transvection h.symm (1 : E), LinearRoot.diag h c]
  have hm (x : SL(2,E)) (hx : x ∈ s) : x ∈ listGroup s := Subgroup.subset_closure hx
  refine ⟨s,top_unique (fun g _ => rank_two _ hc ?_ ?_ ?_ g),rfl⟩
  all_goals apply hm; simp [s]

/-- The additive root survives every central quotient of a group
containing a copy of SL₂. -/
theorem LinearRoot.central (f : SL(2,E) →* G) (hf : Function.Injective f)
    (q : G →* T) (hk : q.ker ≤ Subgroup.center G) : PowerScalars T E 2 := by
  let h : (0 : Fin 2) ≠ 1 := by decide
  apply image h (q.comp f)
  intro x hx
  apply survives h x
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply hf
  rw [map_mul,map_mul]
  exact Subgroup.mem_center_iff.mp (hk (show f _ ∈ q.ker from hx)) _

namespace Symplectic

variable [Algebra F E] {ℓ : E →ₗ[F] F}
variable (q : Sp ℓ →* T) (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center (Sp ℓ))

include hq hk in
theorem four [Finite E] [IsSimpleGroup T] (hl : ℓ 1 = 1) :
    ∃ s : List T, listGroup s = ⊤ ∧ s.length = 4 := by
  obtain ⟨s,hs,hl'⟩ := LinearRoot.generators (E := E)
  have hn : q (transvection ℓ (1,0)) ≠ 1 := fun he => noncentral hl (hk he)
  exact ⟨_, (reaches.map q hq).generators hn hs,by simp [hl']⟩

include hq hk in
theorem small [Finite F] [Finite E] [Finite T] [Nontrivial T] {d : ℕ}
    (hd : EmbedsSym d T) : Nat.card T ≤ (Scales.mk d).P ^ 16 := by
  let _ : Finite (Sp ℓ) := Finite.of_injective (fun g : Sp ℓ => g.val.toFun)
    (fun _ _ h => ext (congrFun h))
  have ht := LinearRoot.central _ (injective ℓ) q hk
  have hf : Function.Injective (fun g : Sp ℓ => g.val.toLinearMap) :=
    LinearEquiv.toLinearMap_injective.comp Subtype.val_injective
  exact Simple.linear_root hd ht (by decide) hd.two_le _ hf q hq
    (show Nat.card (E × E) ≤ Nat.card E ^ 2 by rw [Nat.card_prod,pow_two])

include hq hk in
theorem small_aut [Finite F] [Finite E] [Finite T] [IsSimpleGroup T] {d : ℕ}
    (hl : ℓ 1 = 1) (hd : EmbedsSym d T) : Nat.card (MulAut T) ≤ (Scales.mk d).P ^ 64 := by
  obtain ⟨s,hs,hl'⟩ := LinearRoot.generators (E := E)
  have hn : q (transvection ℓ (1,0)) ≠ 1 := fun he => noncentral hl (hk he)
  exact (reaches.map q hq).small_aut hn hs hl'.le (small q hq hk hd)

end Symplectic
end GI
