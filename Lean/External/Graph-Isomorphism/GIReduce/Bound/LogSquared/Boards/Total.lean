module

public import GIReduce.Bound.LogSquared.Boards.Width

@[expose] public section

/-!
# Paying for every padded row with the least admissible weight
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover
open GI.Abelian.Heavy.Compute.Central GI.Faithful Subgroup Function

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    {n : ℕ} {C : Chart H Q I n} (h : C.Valid q π e)
    {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal] (ha : ∀ i, Heavy.Accept (E i))

    {T : Type} [Group T] (M : Match.Common π e T)

variable (l : List H) (hl : listGroup l = ⊤)

variable {d : ℕ} (hg : GammaHat d G) (main : GI.CFSG)
include hg main

theorem padded_bound (δ : I) {v : ℕ} (had : Admissible (K δ) v)
    (eqv : ∀ i, Nonempty (K i ≃* K δ)) :
    2 * rowWidth h ha M l hl ≤ v * span d := by
  rw [Nat.mul_comm 2, ← Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  apply width_le
  intro i
  obtain ⟨f⟩ := eqv i
  let p := f.toMonoidHom.comp (h.entry i)
  obtain ⟨hA,hW⟩ := h.board_spec ha i
  have he : (h.board ha i).A = p.ker :=
    hA.trans (MonoidHom.ker_comp_of_injective _ _ f.injective).symm
  have hw : (h.board ha i).W = (E δ).comap p := by
    rw [hW,← (ha i).transport (ha δ) f]
    ext x
    rw [mem_comap,mem_comap]
    constructor
    · exact fun hx => ⟨_,hx,rfl⟩
    rintro ⟨z,hz,hz'⟩
    exact f.injective hz' ▸ hz
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [Nat.mul_comm]
  have hc := ((h.board ha i).counts (f.surjective.comp (h.entry_onto i)) he hw (ha δ)).2 v had
  apply (Nat.mul_le_mul_left 2 (size (system h ha M l hl) i (embeds h ha hg) main)).trans
  rw [mul_left_comm,Nat.mul_comm v]
  exact Nat.mul_le_mul_left _ hc

theorem all_rows [Fintype I] (i : I) {v : I → ℕ} (had : ∀ j, Admissible (K j) (v j))
    (eqv : ∀ i j, Nonempty (K i ≃* K j)) :
    2 * (Fintype.card I * rowWidth h ha M l hl) ≤ total v * span d := by
  obtain ⟨δ,hδ⟩ := GeneralPair.minimum v i
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ (padded_bound h ha M l hl hg main δ (had δ)
    (fun j => eqv j δ))).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hδ

end GI.LogSquared.Boards
end
