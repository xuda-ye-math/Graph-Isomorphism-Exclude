module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Bounds
public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Motion
public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Display

@[expose] public section

/-!
# A common visible width for all selected rows

Take the maximum of the lengths in row order. Each row satisfies
the order budget. For the aggregate budget one can price every row
using any one of the isomorphic groups, in particular the one with
least admissible weight.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Abelian.Heavy.Compute.Central GI.Faithful Subgroup Function

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    {n : ℕ} {C : Chart H Q I n} (h : C.Valid q π e)
    {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal] (ha : ∀ i, Heavy.Accept (E i))


namespace Valid

def markWidth :=
  (C.rows.map fun i => (h.board ha i).points.length).foldr max 0

theorem mark_le (i : I) : (h.board ha i).points.length ≤ h.markWidth ha := by
  have aux (n : ℕ) (s : List ℕ) (hs : n ∈ s) : n ≤ s.foldr max 0 := by
    induction s with
    | nil => contradiction
    | cons x l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hs with rfl|hn
      · exact le_max_left _ _
      exact (ih hn).trans (le_max_right _ _)
  exact aux _ _ (List.mem_map.mpr ⟨i,C.complete i,rfl⟩)

theorem markWidth_le {b : ℕ} (hb : ∀ i, (h.board ha i).points.length ≤ b) :
    h.markWidth ha ≤ b := by
  suffices aux : ∀ l : List I, (l.map fun i => (h.board ha i).points.length).foldr max 0 ≤ b from
    aux C.rows
  intro l
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih => exact max_le (hb i) ih

omit [DecidableEq H] [∀ i, Finite (K i)] in
private theorem gamma {d : ℕ} (e : π.ker ≃* (∀ i, K i)) (hg : GammaHat d G) (i : I) :
    GammaHat d (K i) := by
  let f := (Pi.evalMonoidHom K i).comp e.toMonoidHom
  have hf : Surjective f := fun t => ⟨e.symm (Pi.mulSingle i t),by simp [f]⟩
  exact GammaHat.of_surjective f hf (hg.subgroup π.ker)

variable {d a : ℕ} (hg : GammaHat d G) (ord : Simple.ExceptionalOrder.{0} d a)

include hg ord

theorem markWidth_log {s : ℕ} (hs : ∀ i, Nat.clog 2 (Nat.card (K i)) ≤ s) :
    h.markWidth ha ≤ (s+1) * (Scales.mk d).P ^ (33+a) := by
  apply h.markWidth_le ha
  intro i
  obtain ⟨hA,hW⟩ := h.board_spec ha i
  exact ((h.board ha i).points_log (h.entry_onto i) hA hW (gamma e hg i) ord (ha i)).trans
    (Nat.mul_le_mul_right _ ((hs i).trans (Nat.le_succ _)))

theorem markWidth_admissible (δ : I) {v : ℕ} (had : Admissible (K δ) v)
    (eqv : ∀ i, Nonempty (K i ≃* K δ)) :
    2 * h.markWidth ha ≤ v * (Scales.mk d).P ^ (33+a) := by
  rw [Nat.mul_comm 2, ← Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  apply h.markWidth_le ha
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
  exact (h.board ha i).points_admissible (f.surjective.comp (h.entry_onto i))
    he hw (gamma e hg δ) ord (ha δ) had

theorem markWidth_total [Fintype I] (i : I) {v : I → ℕ} (had : ∀ j, Admissible (K j) (v j))
    (eqv : ∀ i j, Nonempty (K i ≃* K j)) :
    2 * (Fintype.card I * h.markWidth ha) ≤ total v * (Scales.mk d).P ^ (33+a) := by
  obtain ⟨δ,hδ⟩ := GeneralPair.minimum v i
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ (h.markWidth_admissible ha hg ord δ (had δ)
    (fun j => eqv j δ))).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hδ

end Valid
end GI.Abelian.Preliminary.Cover.Chart

