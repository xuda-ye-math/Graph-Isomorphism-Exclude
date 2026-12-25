module

public import GIReduce.Vector.Homogeneous.Quartic.Cyclic.Radical

@[expose] public section

/-!
# Bounded class-two search on a represented kernel

Each round tests the center. A split returns immediately. Otherwise
the algorithm computes a centralizer, projects its radical, and either
finishes by the two local tests or strictly increases the class-two
layer. The ambient permutation degree determines the recursion limit.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Quartic Subgroup

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {A : Relative N u w t}

namespace CoreSearch

variable (s : A.CoreSearch)

theorem height : Nat.log 2 s.E.index ≤ Fintype.card P ^ 2 := by
  have h := Nat.log_mono_right (b := 2) ((Nat.le_of_dvd Nat.card_pos s.E.index_dvd_card).trans
    A.kernel_size)
  rwa [Nat.log_pow (by decide : 1 < 2)] at h

variable [DecidableEq P]

def round :
    A.PreparedTest ⊕ {v : A.CoreSearch // Nat.log 2 v.E.index < Nat.log 2 s.E.index} := by
  let B := innerCenter s.E
  have hn := s.stage.center_normal
  have : B.Normal := Normal.of_map_subtype hn
  match ht : (A.candidateOf B hn s.base.gens s.base.image).scan with
  | some z => exact .inl (.inr z)
  | none =>
    have h : s.OneType := (A.candidateOf_none B hn _ s.base.image).mp ht
    let l := s.central h
    let r := s.radical l
    if he : s.check r 0 then
      exact .inl (A.prepareCore (s.stop r he) s.base.gens s.base.generated l.gens l.generated)
    else
      exact .inr (s.advance r h he)

def walk : (m : ℕ) → (s : A.CoreSearch) → Nat.log 2 s.E.index < m → A.PreparedTest
  | 0,_,h => False.elim (Nat.not_lt_zero _ h)
  | m+1,s,h =>
    match s.round with
    | .inl z => z
    | .inr v => walk m v.val (lt_of_lt_of_le v.property (Nat.le_of_lt_succ h))

end CoreSearch

variable [DecidableEq P] (A : Relative N u w t)

def searchFrom (l : List N.G) (hl : listGroup l = A.denote.ker) : A.PreparedTest :=
  let s := CoreSearch.initial A l hl
  CoreSearch.walk (Fintype.card P ^ 2 + 1) s (Nat.lt_succ_of_le s.height)

end GI.Vector.Homogeneous.Relative
