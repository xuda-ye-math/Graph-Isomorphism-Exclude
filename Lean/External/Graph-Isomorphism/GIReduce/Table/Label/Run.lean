module

public import GIReduce.Table.Label.Refine

@[expose] public section

/-!
# Sparse label matching by recursion on the subgroup data

The recursive program accepts any rectangular table on index lists with
decidable equality. Intermediate table cells and the final answer all
use generator cosets in the original acting group. The proof only needs
the service to answer the queries actually issued by the program.
-/

namespace GI.Tables.Label.Scheme

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)

def run : {M K : Subgroup H} → Scheme H M K →
    {I J : Type} → [DecidableEq I] → [DecidableEq J] → Worker R r t H I J
  | _, _, .point p, _, _, _, _ => p.solve S r t hd
  | _, _, .group n _ low high, _, _, _, _ => groupStep S n (run low) (run high)
  | _, _, .refine e child, _, _, _, _ =>
    letI := S.base.injective.decidableEq
    refineStep S hd e (run child)

variable [DecidableEq I] [DecidableEq J] {M K : Subgroup H}
    (D : Scheme H M K) (f : Replies R r t)

theorem correct : Worker.Correct f (D.run (I := I) (J := J) S r t hd) M K := by
  induction D generalizing I J with
  | point p => exact p.correct S hd f
  | group n le _ _ ih₁ ih₂ => exact groupStep_correct S n _ _ f le ih₁ ih₂
  | refine e _ ih =>
    let := S.base.injective.decidableEq
    exact refineStep_correct S hd e _ f ih

theorem compact : Worker.CompactAnswers f (D.run (I := I) (J := J) S r t hd) := by
  induction D generalizing I J with
  | point p => exact fun L B c => p.solve_small S r t hd L B c f
  | group n _ _ _ _ ih => exact groupStep_compact S n _ _ f ih
  | refine e =>
    let := S.base.injective.decidableEq
    exact refineStep_compact S hd e _ f

theorem exact (L : Side H I) (B : Side H J) (c : Grid H I J)
    (h : Sound M K L B (values c)) (hv : Valid f (D.run S r t hd L B c)) :
    Exact ((D.run S r t hd L B c).run f) (Match L B (values c)) :=
  D.correct S r t hd f L B c _ h (fun _ _ _ _ => rfl) hv

end GI.Tables.Label.Scheme
