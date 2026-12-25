module

public import GIReduce.Bound.LogSquared.Synchronized.Reach

@[expose] public section

/-!
# All block marks fit a single row of the comparison
-/
noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Synchronized
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
  GI.Faithful.Ordinary.Frame
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Match
open GI.Abelian.Preliminary.Match.Motion GI.FiniteAlgebra.Transport Track Focused
universe v z
variable {d k n s e : ℕ} {j : Internal d} {R : Frame j} {Y : Mixed.State}
  {Q G H : Type} [Group Q] [Group G] [Group H] {D : Window Q k n}
  (P : Panel D G) (B : Panel D H) (M : Numbered d (s+n) G)
  (L : Numbered d (s+n) H) (U : Numbered d s Q)

theorem aggregate (main : GI.CFSG) (path : Reaches R e Y)
    (hs : s ≤ Y.topDomain) (hk : k ≤ Y.mass) (h : 2*n ≤ Y.mass * Boards.span d)
    (he : k = 1) :
    (P.paired B M L U).width^3 ≤ Early.degree j e := by
  suffices ∀ r, n = k*r → (P.paired B M L U).width^3 ≤ Early.degree j e by
    exact this n (by rw [he,one_mul])
  intro r hr
  subst n
  exact Selected.panel main path P B M L U hs hk h

theorem letter_bound (h : 2*n ≤ Y.mass * Boards.span d) (hm : Y.mass ≤ 2*R.maxLog) :
    n ≤ Early.letters R := by
  have h₁ := h.trans (Nat.mul_le_mul hm (Marks.narrow d))
  rw [Nat.mul_assoc,Nat.mul_comm R.maxLog] at h₁
  exact Nat.le_of_mul_le_mul_left h₁ (by decide)

theorem fiber (i : Fin k) : Nat.card ((P.paired B M L U).B.fiber i) ≤ n :=
  (Nat.card_le_card_of_injective (fun p : (P.twin B).fiber i => p.val)
    Subtype.val_injective).trans (Nat.card_fin _).le

end GI.LogSquared.Wide.Synchronized
end
