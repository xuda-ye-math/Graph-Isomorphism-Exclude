module

public import GITheory.LogSquared.Classical.SpOdd
public import GITheory.LogSquared.Classical.SpMarks

@[expose] public section

/-!
# The symplectic flag in odd characteristic
-/

namespace GI.LogSquared.Classical.Twist.Data.Symplectic
open CFSG.Open Matrix
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] {n : ℕ}

variable [Fintype F] {p r m : ℕ} [CharP F p]

theorem odd_step (H : CatalogCover (StatedSp (n+1) F)) (L : CatalogCover (StatedSp n F))
    (hF : Nat.card F = p^r) (h : (2 : F) ≠ 0) (hn : 16 ≤ 2*n)
    {ι : StatedSp (n+1) F →* StatedSp m F} {i : Col (n+1) F →+ Col m F}
    (e : Slice ι i) (tail : Ladder.{0} (Col m F) p (p^r) 2 (ι.comp embed) (2*n)) :
    Ladder.{0} (Col m F) p (p^r) 2 ι (2*(n+1)) := by
  let _ := H.perfect
  let _ := L.perfect
  let _ := H.simple
  obtain ⟨v,hv⟩ := marks e
  rw [Nat.mul_succ]
  refine Ladder.next tail hn v hv parameters _ (QuotientGroup.mk'_surjective _)
    (scalar_kernel (StatedSp (n+1) F)) (test_image (n := n) h)
    ⟨r,hF⟩ ⟨r*(2*n),?_⟩ ?_ ⟨r*(2*m),?_⟩ (prime_exponent p)
    (fun x => ⟨fun _ => x,fun _ hg => hg 0⟩) (i.comp inside) shift
    (fun _ _ => rfl) ?_ L.split
  · rw [col_size,hF,← pow_mul]
  · rw [col_size,hF]
  · rw [col_size,hF,← pow_mul]
  exact Inclusion.ambient (P := parameters) (e.comp inclusion)
    (form m F).odd_hit invariant

theorem odd_flag (cover : ∀ j, 8 ≤ j → CatalogCover (StatedSp j F))
    (hF : Nat.card F = p^r) (h : (2 : F) ≠ 0) (hn : 8 ≤ n)
    {ι : StatedSp n F →* StatedSp m F} {i : Col n F →+ Col m F} (e : Slice ι i) :
    Ladder.{0} (Col m F) p (p^r) 2 ι (2*n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases low : 2*(n+1) ≤ 19
    · exact small_flag e (by omega) low
    exact odd_step (cover _ hn) (cover _ (by omega)) hF h (by omega) e
      (ih (by omega) (e.comp inclusion))

theorem odd_ladder (cover : ∀ j, 8 ≤ j → CatalogCover (StatedSp j F))
    (hF : Nat.card F = p^r) (h : (2 : F) ≠ 0) (hn : 8 ≤ n) :
    Ladder.{0} (Col n F) p (p^r) 2 (MonoidHom.id (StatedSp n F)) (2*n) :=
  odd_flag cover hF h hn (Inclusion.refl _ _)

end
end GI.LogSquared.Classical.Twist.Data.Symplectic
