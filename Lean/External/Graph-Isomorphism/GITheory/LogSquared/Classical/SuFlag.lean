module

public import GITheory.LogSquared.Classical.SuMarks

@[expose] public section

/-!
# Removing hyperbolic pairs in every unitary dimension
-/

namespace GI.LogSquared.Classical.Twist.Data.Unitary
open CFSG.Open GI.Height.OuterBudget.Unitary Multiplicative
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] [StarRing F] {n q : ℕ}

variable [Fintype F] {p r m : ℕ} [hp : Fact p.Prime] [CharP F p]

omit [StarRing F] [Field F] [Fact p.Prime] [CharP F p] in
theorem col_card (hF : Nat.card F = (p^r)^2) (n : ℕ) :
    Fintype.card (Col n F) = p^((r*2)*n) := by
  unfold Col
  rw [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card,hF,← pow_mul,← pow_mul,Nat.mul_assoc]

theorem step (d : Model F (p^r))
    (H : CatalogCover (StatedSU (n+2) (p^r) F)) (L : CatalogCover (StatedSU n (p^r) F))
    (hF : Nat.card F = (p^r)^2) (hn : 16 ≤ n)
    {ι : StatedSU (n+2) (p^r) F →* StatedSU m (p^r) F} {i : Col (n+2) F →+ Col m F}
    (e : Slice d ι i) (tail : Ladder.{0} (Col m F) p (p^r) 2 (ι.comp (embed d)) n) :
    Ladder.{0} (Col m F) p (p^r) 2 ι (n+2) := by
  let _ := Fintype.ofFinite (traceZero F)
  let _ := H.perfect
  let _ := L.perfect
  let _ := H.simple
  obtain ⟨v,hv⟩ := marks e
  refine Ladder.next tail hn v hv (parameters d) _ (QuotientGroup.mk'_surjective _)
    (scalar_kernel (StatedSU (n+2) (p^r) F)) (test_image d)
    (trace_card hp.out hF) ⟨_,col_card hF n⟩ ?_ ⟨_,col_card hF m⟩ ?_
    (fun x => ⟨fun _ => x,fun _ hg => hg 0⟩) (i.comp (inside d)) action
    (fun _ _ => rfl) ?_ L.split
  · rw [col_card hF,← pow_mul]
    exact Nat.pow_le_pow_right hp.out.pos (Nat.mul_le_mul_right _ (by omega))
  · intro b
    rw [← Nat.cast_smul_eq_nsmul F,CharP.cast_eq_zero F p,zero_smul]
  exact Inclusion.ambient (P := parameters d) (e.comp (inclusion d))
    (detect d.trace d.z) (pair_inv d)

theorem flag (d : Model F (p^r))
    (cover : ∀ j, 16 ≤ j → CatalogCover (StatedSU j (p^r) F))
    (hF : Nat.card F = (p^r)^2) (hn : 16 ≤ n)
    {φ : StatedSU n (p^r) F →* StatedSU m (p^r) F} {k : Col n F →+ Col m F} (e : Slice d φ k) :
    Ladder.{0} (Col m F) p (p^r) 2 φ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases low : n ≤ 19
    · exact small_flag e hn low
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    exact step d (cover _ hn) (cover _ (by omega)) hF (by omega) e
      (ih j (by omega) (by omega) (e.comp (inclusion d)))

omit [StarRing F] in
theorem ladder (cover : ∀ j, 16 ≤ j → CatalogCover (StatedSU j (p^r) F))
    (hF : Nat.card F = (p^r)^2) (hr : 1 ≤ r) (hn : 16 ≤ n) :
    Ladder.{0} (Col n F) p (p^r) 2 (MonoidHom.id (StatedSU n (p^r) F)) n := by
  let _ : StarRing F :=
    { star := iterateFrobenius F p r
      star_involutive := by
        intro x
        change (x ^ (p ^ r)) ^ (p ^ r) = x
        rw [← pow_mul,← pow_two,← hF,Nat.card_eq_fintype_card,FiniteField.pow_card]
      star_mul := fun x y => (map_mul (iterateFrobenius F p r) x y).trans (mul_comm _ _)
      star_add := map_add (iterateFrobenius F p r) }
  have hq : 2 ≤ p ^ r := hp.out.two_le.trans (Nat.le_self_pow (by omega) _)
  obtain ⟨z,hz⟩ := GI.Simple.ClassicalBridge.power_moved hq hF
  change star z ≠ z at hz
  obtain ⟨k,hk⟩ := GI.Hermitian.trace_one hz
  let d : Model F (p^r) := ⟨fun _ => rfl,z,hz,k,hk⟩
  exact flag d cover hF hn (Inclusion.refl _ _)

end
end GI.LogSquared.Classical.Twist.Data.Unitary
