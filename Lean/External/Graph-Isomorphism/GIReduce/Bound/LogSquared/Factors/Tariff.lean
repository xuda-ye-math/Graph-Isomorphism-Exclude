module

public import GIReduce.Bound.LogSquared.Factors.Child

@[expose] public section

/-!
# Separating the outer fee from the individual table requests

A port with no individual surcharges can be charged for its local
work once at the enclosing merge. This condition only concerns the
query syntax. A bit implementation must justify the enclosing fee.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {G L : Type} [Group G] [Group L] {k s n m d B V : ℕ} {μ : G →* L}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered k s G) {I : Interface d} (hg : Port I B μ) (rels : List G) (hr : listGroup rels = μ.ker)

structure Port.NoSurcharge (P : Port I B μ) : Prop where
  star {X : Type} [Group X] (i : X →* G) {k s n m : ℕ} (R : Numbered k s X)
    {ρ : RightAction X (Fin n)} {σ : RightAction X (Fin m)}
    (p : Layer ρ σ) (a : Fin m) (c : Cells X n) (u : X) (l : List (σ.stabilizer a))
    (hl : Image.Covers (p.children a).action l) (hw : (p.children a).points.length ≤ B)
    (hf : (μ.comp i).ker ≤ ρ.toPerm.ker) (rels : List X) (hr : listGroup rels = (μ.comp i).ker)
    (f : Reply I) : (P.star i R p a c u l hl hw hf rels hr).query.localCost f = 0
  common {X : Type} [Group X] (i : X →* G) {k s : ℕ} (R : Numbered k s X)
    (rels : List X) (hr : listGroup rels = (μ.comp i).ker) (x y : Answer X)
    (f : Reply I) : (P.common i R rels hr x y).query.localCost f = 0

variable {hg} (hp : hg.NoSurcharge)

theorem Port.NoSurcharge.pull {H : Type} [Group H] (hp : hg.NoSurcharge) (i : H →* G) :
    (hg.pull i).NoSurcharge where
  star j := hp.star (i.comp j)
  common j := hp.common (i.comp j)

omit [Group G] in
theorem matrix_fee (call : Fin m → Fin m → Solver I (Answer G)) (f : Reply I)
    (h : ∀ i j, (call i j).localCost f = 0) : (matrix call).localCost f = 0 := by
  rw [matrix,Query.localCost_bind,Query.localCost,Collect.localCost]
  simp [h]

end GI.LogSquared.Star

namespace GI.LogSquared.Wide.SplitFrame
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} {S : Split R}

set_option maxHeartbeats 600000 in
theorem noSurcharge (h : Fits S F c w u N t) : (port h).NoSurcharge where
  star := by
    intro X inst i k s n m A ρ σ p a M v l hl hw hf rels hr f
    change (((room h).pull i).step A p a M v l hl R.classBound hf hw rels).localCost f = 0
    unfold Room.step
    split <;> rfl
  common := by
    intro X inst i k s A rels hr x y f
    change (((room h).pull i).meet A rels x y).localCost f = 0
    cases x <;> cases y <;> rfl

end GI.LogSquared.Wide.SplitFrame
