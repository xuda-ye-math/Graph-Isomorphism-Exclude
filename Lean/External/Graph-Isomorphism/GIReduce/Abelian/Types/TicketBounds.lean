module

public import GIReduce.Abelian.Types.RequestSizes
public import GIReduce.Abelian.Types.Submit

@[expose] public section

/-!
# Bounded answers through all stages of the principal computation

The local answers are shortened before use. The caller need only
compress the available top's output. All size bounds below hold even
for incorrect answers.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.Abelian.Preliminary GI.Faithful

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q) (C : D.Chart N.action)

variable [DecidableEq P] {m : ℕ} (R : Numbered d m Q)
    (x y : N.V) (f : Replies N s D C)

def secondBound (m : ℕ) := m^2 + (roster N s hs hn).length *
  (Fintype.card P * Fintype.card P + (m + Fintype.card P) * (Fintype.card P + m))

def firstBound (m : ℕ) := secondBound N s hs hn m +
  (N.gens.length + (m + C.width) * (C.width + m))

def GridShort (W : Grid N s) : Prop :=
  ∀ i j z, W i j = some z → z.generators.length ≤ Nat.card P * Nat.card P

def TopShort (I : Tables.Input Q) : Prop :=
  I.rows = (roster N s hs hn).length ∧
    ∀ i j z, I.cell i j = some z → z.generators.length ≤ Nat.card P * Nat.card P

def ListsFit (m : ℕ) (v : Request C.map.range) : Prop :=
  v.first.length ≤ firstBound N s hs hn D C m ∧
  v.second.generators.length ≤ secondBound N s hs hn m

def TopCompact (m : ℕ) : Prop :=
  ∀ I : Tables.Input Q, ∀ z, f (.table I) = some z → z.generators.length ≤ m ^ 2

variable (W : Grid N s) (hw : GridShort N s W)

include hw in
theorem submit_bounds (t : Tables.Answer Q) (b : Tables.Answer (listGroup s))
    (ht : ∀ z, t = some z → z.generators.length ≤ m ^ 2)
    (v : Request C.map.range)
    (hv : v ∈ (submit N s hs hn D C R W t b).requests (preliminaryService N s D C f)) :
    ListsFit N s hs hn D C m v := by
  let _ := labelEq N s
  let _ := labelType N s hs hn
  exact (recovery N s D R.action R.injective).issue_lengths N.action W
    (roster N s hs hn) (roster_full N s hs hn) t C N.gens N.generated
    (asMembers (listGroup s) s rfl) (asMembers_generated _ _ _) R.action R.injective
    (allRows N s (anchor N s hs hn) (fun _ _ => b) hs hn D) N.domain
    (preliminaryService N s D C f) (Fintype.card P * Fintype.card P) (m^2)
    (by simpa only [GridShort,Nat.card_eq_fintype_card] using hw) ht v hv

omit [DecidableEq P] in
include hw in
theorem checked_short (I : Tables.Input Q)
    (hI : checkedTop N s hs hn W D R = some I) :
    TopShort N s hs hn I := by
  simp only [checkedTop] at hI
  split at hI
  · cases Option.some.inj hI
    exact ⟨rfl,grid_short N s hs hn W D hw⟩
  · contradiction

end GI.Vector.Affine.Frame.Types
