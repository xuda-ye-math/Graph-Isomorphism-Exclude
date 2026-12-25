module

public import GIMachine.Quartic.Affine.Merged.Interface
public import GIMachine.Quartic.Solvable.Selection.Cosets

@[expose] public section

/-!
# Representatives for a visible index upper bound

Subgroup orders can be exponentially larger than their index. A
successful capped orbit search is unchanged by increasing both the
fuel and the cap. Thus the index need never be decoded in unary.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Merged

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic

open GI.Position.Batches GI.Tables.Bounded GI.RAM.First.Affine.Chart

private theorem success {G X : Type} [Group G] [DecidableEq X]
    (ρ : RightAction G X) (x : X) (s : List G) {c b i j : ℕ} (hc : c ≤ b)
    (hi : i ≤ j) {l out : List G} (h : search ρ x s c i l = some out) :
    search ρ x s b j l = some out := by
  induction i generalizing j l with
  | zero => contradiction
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [search] at h ⊢
      split at h
      · rw [ite_eq_left ‹_›]
        exact h
      rename_i hn
      rw [ite_eq_right hn]
      split at h
      · rename_i ht
        rw [ite_eq_left (ht.trans hc)]
        exact ih (Nat.le_of_succ_le_succ hi) h
      contradiction

private theorem same {G : Type} [Group G] [Finite G] (K : Subgroup G)
    (member : G → Bool) (ok : ∀ g, member g = true ↔ g ∈ K)
    (s : List G) {c b : ℕ} (hi : K.index ≤ c) (hb : c ≤ b) :
    tails K member ok s b = tails K member ok s c := by
  let := cosetEq K member ok
  have h : GI.FiniteAlgebra.Transport.Small (cosets K) c (listGroup s)
      (QuotientGroup.mk 1) := by
    intro t _
    let := Fintype.ofFinite (G ⧸ K)
    rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card] at hi
    exact t.card_le_univ.trans hi
  obtain ⟨l,hl⟩ := h.representatives
  have hh : GI.Tables.Bounded.representatives (cosets K) (QuotientGroup.mk 1) s b = some l :=
    success _ _ _ hb hb hl
  simp only [tails,hh,hl]

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {C : ∀ a, (M a).LetterCover} {b : α → ℕ}

theorem representatives (h : Data Γ u x) (view : ∀ a, Descent.View (M a) (u a))
    (hc : Principal.Covered Γ u C) (hb : Num Γ b) (hi : ∀ a, (C a).index ≤ b a) :
    PermList Γ (fun a => (C a).representatives.map (u a)) := by
  let K := fun a => (C a).H
  let _ : ∀ a, Finite (M a).G := fun a => Finite.of_injective _ (view a).faithful
  have ht : Seed.Matches Γ (fun a => cosets (K a)) (fun _ => QuotientGroup.mk 1) u := by
    intro β Δ e port hp r t hr ht
    have hn := h.degree.pull e port hp
    have hy := PermList.member (Word.pull hc.gens e port hp) (hr.mul (ht.inv hn) hn) hn
    apply hy.congr
    intro z
    change bit (u (e z) (r z) * (u (e z) (t z))⁻¹ ∈
      listGroup ((C (e z)).gens.map (u (e z)))) = _
    rw [← map_inv,← map_mul,listGroup_map,Subgroup.mem_map_iff_mem (view (e z)).faithful]
    exact congrArg bit (propext (cosets_iff _ _ _).symm)
  have hg := Solvable.Selection.tails_word K u (fun a => (M a).gens)
    (fun a => Sift.fastMember (M a).π (M a).points (C a).gens)
    (fun a => Sift.fastMember_correct (M a).π (M a).faithful (M a).points
      (M a).full (C a).gens) h.degree hb h.perms
    (fun a => (C a).index_eq.ge.trans (hi a)) ht
  apply Word.congr hg
  intro a
  have he := same (K a) (Sift.fastMember (M a).π (M a).points (C a).gens)
    (Sift.fastMember_correct (M a).π (M a).faithful (M a).points
      (M a).full (C a).gens) (M a).gens (C a).index_eq.ge (hi a)
  exact congrArg (fun l => (Codec.permutation (m a)).list.put (l.map (u a))) he

end GI.RAM.First.Quartic.Inflation.Affine.Merged
