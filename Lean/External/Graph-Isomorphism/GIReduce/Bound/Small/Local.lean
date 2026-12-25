module

public import GIReduce.Bound.Small.Faithful
public import GIReduce.Bound.Small.Listing

@[expose] public section

/-!
# Projected intersection when one local quotient can be listed

The anchor domain contains only q copies of the local quotient, plus
the original faithful permutation domain. The visit bound depends on
q alone. In particular it is independent of the local order and of
the order of the ambient wreath product.
-/

namespace GI.Faithful.TopQuestion

open GI.Position GI.Position.Batches GI.Position.Equalizer

variable {d : ℕ} (t : TopQuestion d)

def points := t.q + t.q * t.J.degree

def faithful : t.Source →* Equiv.Perm (Fin t.points) :=
  Wreath.numbered t.q t.J.cover.group.subtype

theorem faithful_injective : Function.Injective t.faithful :=
  Wreath.numbered_injective _ _ t.J.cover.group.subtype_injective

theorem points_bound : t.points ≤ t.measure ^ 2 := by
  have hn := t.degree_le
  rw [points, Nat.add_comm,← Nat.mul_succ,pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

def scan (cap : ℕ) : Option t.Reply :=
  Relative.attempt t.left t.right t.faithful t.faithful_injective cap

theorem scan_good {cap : ℕ} {r : t.Reply} (hr : t.scan cap = some r) : t.Good r := by
  obtain ⟨he,_,hl⟩ := Relative.attempt_good _ _ _ _ _ hr
  exact ⟨he,fun z hz => (hl z hz).trans
    ((Nat.pow_le_pow_left t.points_bound 2).trans_eq (pow_mul _ 2 2).symm)⟩

theorem scan_iff (cap : ℕ) :
    (t.scan cap).isSome ↔ Relative.smaller t.left t.right ≤ cap :=
  Relative.attempt_iff _ _ _ _ _

abbrev target := Wreath.map (Fin t.q) t.J.cover.project

abbrev Space := Fin t.points ⊕ (Fin t.q × t.J.cover.denote)

def anchors : Domain t.target t.Space :=
  Positions.combined _ (RightAction.ofPerm t.faithful)
    (by rw [RightAction.toPerm_ofPerm]; exact t.faithful_injective)
    (List.finRange _) List.mem_finRange (List.finRange _) List.mem_finRange
    t.J.listing t.J.covers

theorem space_card : Nat.card t.Space = t.points + t.q * t.J.order := by
  rw [Space,Nat.card_sum,Nat.card_prod,Nat.card_fin,Nat.card_fin,t.J.order_eq]

theorem space_length : t.anchors.points.length = Nat.card t.Space := by
  rw [space_card,anchors,Positions.combined,List.length_append,List.length_map,List.length_map,
    List.length_product,List.length_finRange,List.length_finRange,t.J.length]

def pair : Coupling.Pair t.Source := ⟨t.left,t.right⟩

def listed : t.Reply :=
  letI := t.J.eqDenote
  letI := t.J.enumeration
  intersect t.anchors (Positions.numbers _) t.pair

theorem listed_good : t.Good t.listed := by
  let _ := t.J.eqDenote
  let _ := t.J.enumeration
  refine ⟨Positions.exact t.anchors (Positions.numbers _) t.pair t.right_full,?_⟩
  intro z hz
  have hu := Positions.short t.anchors (Positions.numbers _) t.pair
    t.faithful t.faithful_injective hz
  rw [Nat.card_fin] at hu
  exact hu.trans ((Nat.pow_le_pow_left t.points_bound 2).trans_eq (pow_mul _ 2 2).symm)

def visits :=
  letI := t.J.eqDenote
  letI := t.J.enumeration
  (run t.anchors (Positions.numbers _) t.pair).visits

theorem visits_bound : t.visits ≤ 2 ^ (6*d) := by
  let _ := t.J.eqDenote
  let _ := t.J.enumeration
  exact (Equalizer.visits t.anchors (Positions.numbers _) t.pair).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      ((Fintype.card_fin _).le.trans t.short)))

end GI.Faithful.TopQuestion
