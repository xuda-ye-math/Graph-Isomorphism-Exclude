module

public import Isomorphism.SingleExponential.Chief.Factor
public import GITheory.Bound.SingleExponential.Scale

@[expose] public section

/-!
# A small-slot transversal with a polynomial cap

Only unrecognized slots use the complete projective transversal.
The cutoff, including one extra bit for the outer automorphism,
fits a fixed power of the original request scale.
-/

noncomputable section

namespace GI.SingleExponential

open GI.Vector.Affine

private theorem pad_bound (t : ℕ) (ht : 0 < t) (q : ℕ) (hq : 17409 ≤ q) :
    2 ^ (17408 * t + 1) ≤ (2 ^ t : ℕ) ^ q := by
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (le_trans (by omega) (Nat.mul_le_mul_left _ hq))

theorem plain_power :
    ∃ b : ℕ, ∀ d : ℕ, 5 ≤ d → 2 ^ (Frame.Chief.letterCut d + 1) ≤ workScale d ^ b := by
  have step (q : ℕ) (hq : 17409 ≤ q) (k : ℕ) (hk : ∀ d : ℕ, 5 ≤ d →
      (Scales.mk d).vectorPad.P ≤ (Scales.mk d).P ^ k) :
      ∀ d : ℕ, 5 ≤ d → 2 ^ (Frame.Chief.letterCut d + 1) ≤ workScale d ^ (64 * k * q) := by
    intro d hd
    have he : (Scales.mk d).vectorPad.P ≤ workScale d ^ (64 * k) := by
      rw [Nat.pow_mul]
      exact (hk d hd).trans (Nat.pow_le_pow_left
        (request_le_work_pow ((by decide : 2 ≤ 5).trans hd)) _)
    rw [Nat.pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left he q)
    exact pad_bound _ (Nat.pow_pos (n := 2) (Scales.mk d).vectorPad.r_pos) q hq
  exact ⟨_,step 17409 le_rfl Scales.vectorPadFactor (fun d hd => (Scales.mk d).vectorPad_P hd)⟩

end GI.SingleExponential

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

open GI.SingleExponential GI.RAM.ShortRead

variable [∀ i, Nontrivial (M i).V]
    (hd : ∀ i, 5 ≤ d i) (hw : Num Γ (fun i => workScale (d i)))
    (main : ∀ _ : α, GI.CFSG.Factors) (hl : ∀ i, ¬(C i).needsLetters (a i))

open GI.Position.Batches GI.Tables.Bounded GI.Sift

private theorem tails_same {J : Type} [Group J] [Finite J] (K : Subgroup J)
    (check : J → Bool) (ok : ∀ g, check g = true ↔ g ∈ K)
    (s : List J) {b c : ℕ} (hb : K.index ≤ b) (hc : K.index ≤ c) :
    tails K check ok s b = tails K check ok s c := by
  let := cosetEq K check ok
  let x : J ⧸ K := QuotientGroup.mk 1
  have hd (n : ℕ) : (stages (cosets K) x s n).length ≤ K.index := by
    let := Fintype.ofFinite (J ⧸ K)
    rw [← reached_card,Subgroup.index_eq_card,Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  obtain ⟨l,hl⟩ := representatives_complete (fun n => (hd n).trans hb)
  obtain ⟨r,hr⟩ := representatives_complete (fun n => (hd n).trans hc)
  obtain ⟨_,i,rfl,hi⟩ := search_success (n := 0) hl ((hd 0).trans hb)
  obtain ⟨_,j,rfl,hj⟩ := search_success (n := 0) hr ((hd 0).trans hc)
  change (representatives (cosets K) x s b).getD [] = (representatives (cosets K) x s c).getD []
  rw [hl,hr,Option.getD_some,Option.getD_some]
  rcases le_total i j with h|h
  · exact Image.stable _ _ _ hi h
  exact (Image.stable _ _ _ hj h).symm

include h ha hd hw main hl in
theorem plainWords :
    PermList Γ (fun i => ((C i).activeRepresentatives (a i)).map (fun g => u i g.val)) := by
  obtain ⟨plainPower,plain_le⟩ := plain_power
  let K := fun i => (ProjectiveImage.image ((C i).activeMotion (a i))).ker
  have hb : ∀ i, (K i).index ≤ workScale (d i) ^ plainPower := by
    intro i
    have he : K i = ((C i).movingAut (a i)).ker := by
      ext g
      exact (C i).fixed_iff (a i) g
    erw [he,Subgroup.index_ker]
    exact ((C i).movingAut (a i)).range.card_le_card_group.trans
      (((C i).plain_size (a i) (main i) (hl i)).trans (plain_le _ (hd i)))
  have lim := Solvable.Selection.tails_word (b := fun i => workScale (d i) ^ plainPower) K
    (fun i => (u i).comp (SlotOrbit.Fix (C i).activePerm (a i)).subtype)
    (fun i => (C i).activeGenerators (a i)) (fun i => (C i).activeTest (a i))
    (fun i => (C i).activeTest_spec (a i)) h.data.degree (Cap.fixed_power hw plainPower)
    (h.activeGens a ha) hb (h.activeMatches a ha)
  apply Word.congr lim
  intro i
  have hold : (K i).index ≤ 2 ^ (20282 * GI.Bound.CurrentTop.eta (d i)) := by
    unfold K
    rw [Subgroup.index_ker]
    exact (C i).relative_order (M i).powerBase.K (main i) (a i)
  exact congrArg (fun l => (Codec.permutation (m i)).list.put
    (l.map (fun g => u i g.val))) (tails_same (K i) ((C i).activeTest (a i))
      ((C i).activeTest_spec (a i)) ((C i).activeGenerators (a i)) (hb i) hold)

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers
