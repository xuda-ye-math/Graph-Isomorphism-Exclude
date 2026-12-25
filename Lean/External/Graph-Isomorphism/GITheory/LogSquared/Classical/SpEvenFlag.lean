module

public import GITheory.LogSquared.Classical.SpEven
public import GITheory.LogSquared.Classical.SpMarks

@[expose] public section

/-!
# Four marks at a time in the even symplectic series
-/

namespace GI.LogSquared.Classical.Twist.Data.Symplectic
open CFSG.Open Matrix
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] {n : ℕ}

variable [Fintype F] {r m : ℕ} [CharP F 2]
    {ι : StatedSp (n+2) F →* StatedSp m F} {i : Col (n+2) F →+ Col m F}

omit [CharP F 2] in
theorem pair_marks (e : Slice ι i) :
    ∃ v : Fin 4 → Col m F, ∀ g, (∀ j, ι g • v j = v j) → ∃ l, pairEmbed l = g := by
  obtain ⟨u,hu⟩ := marks e
  obtain ⟨v,hv⟩ := marks (e.comp inclusion)
  refine ⟨Fin.append u v,fun g hg => ?_⟩
  obtain ⟨k,rfl⟩ := hu g fun j => by simpa using hg (Fin.castAdd 2 j)
  obtain ⟨l,rfl⟩ := hv k fun j => by simpa only [Fin.append_right,MonoidHom.comp_apply] using hg (Fin.natAdd 2 j)
  exact ⟨l,rfl⟩

omit [Field F] [CharP F 2] in
theorem pair_card (hF : Nat.card F = 2^r) (n : ℕ) :
    Fintype.card (Col n F × Col n F) = 2^(r*(2*n)+r*(2*n)) := by
  rw [Fintype.card_prod,col_size,hF,← pow_mul,pow_add]

theorem even_step (H : CatalogCover (StatedSp (n+2) F)) (L : CatalogCover (StatedSp n F))
    (hF : Nat.card F = 2^r) (hn : 16 ≤ 2*n)
    (e : Slice ι i) (tail : Ladder.{0} (Col m F) 2 (2^r) 4 (ι.comp pairEmbed) (2*n)) :
    Ladder.{0} (Col m F) 2 (2^r) 4 ι (2*(n+2)) := by
  let _ := H.perfect
  let _ := L.perfect
  let _ := H.simple
  obtain ⟨v,hv⟩ := pair_marks e
  rw [show 2*(n+2) = 2*n+4 by omega]
  refine Ladder.next tail hn v hv pairParameters _ (QuotientGroup.mk'_surjective _)
    (scalar_kernel (StatedSp (n+2) F)) (pair_test_image (n := n))
    ⟨r+(r+r),?_⟩ ⟨_,pair_card hF n⟩ ?_ ⟨_,pair_card hF m⟩
    (fun b => Prod.ext (prime_exponent 2 b.1) (prime_exponent 2 b.2))
    (marked_pair _ _) (doubleMap ((i.comp inside).comp inside)) (doubleShift shift)
    (fun _ _ => rfl) ?_ L.split
  · rw [Nat.card_prod,Nat.card_prod,hF,pow_add,pow_add]
  · rw [pair_card hF,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  exact Inclusion.ambient (P := pairParameters) ((e.comp inclusion).comp inclusion).even
    (form m F).even_hit (Alternating.even_invariant invariant)

theorem even_flag (cover : ∀ j, 8 ≤ j → CatalogCover (StatedSp j F))
    (hF : Nat.card F = 2^r) (hn : 8 ≤ n)
    {φ : StatedSp n F →* StatedSp m F} {k : Col n F →+ Col m F} (e : Slice φ k) :
    Ladder.{0} (Col m F) 2 (2^r) 4 φ (2*n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases low : 2*n ≤ 19
    · exact small_flag e (by omega) low
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    exact even_step (cover _ hn) (cover _ (by omega)) hF (by omega) e
      (ih j (by omega) (by omega) ((e.comp inclusion).comp inclusion))

theorem even_ladder (cover : ∀ j, 8 ≤ j → CatalogCover (StatedSp j F))
    (hF : Nat.card F = 2^r) (hn : 8 ≤ n) :
    Ladder.{0} (Col n F) 2 (2^r) 4 (MonoidHom.id (StatedSp n F)) (2*n) :=
  even_flag cover hF hn (Inclusion.refl _ _)

end
end GI.LogSquared.Classical.Twist.Data.Symplectic
