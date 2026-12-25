module

public import GIReduce.Table.Label.FrontierPrice
public import GIReduce.Table.Fixed.Merge.Order

@[expose] public section

/-!
# Assembling marked and unmarked point cells

Look up each point in the two label lists. When neither lookup succeeds,
compute and compress the full point transporter. Mixed cells are empty.
The input table need only be correct on the two supplied lists.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

abbrev Grid (H I J : Type) := I → J → Answer H

variable {G H I J : Type} [Group G] [Group H] {s d : ℕ}
    {R : Numbered d s G} (S : Scope R H)

def values (c : Grid H I J) : I → J → Set H :=
  fun i j => (GeneratorCoset.interpret (c i j)).solutions

def Small (s : ℕ) (c : Grid H I J) := ∀ i j, Compact s (c i j)

namespace Point

variable {M K : Subgroup H} (p : Point M K) (L : Side H I) (B : Side H J) (c : Grid H I J)

def pad : Cells H p.size := fun x y =>
  match p.lookup L x, p.lookup B y with
  | some i, some j => c i j
  | none, none => shrink S.base (transporter S.base p.action x y)
  | _, _ => none

theorem pad_values :
    entries (p.pad S L B c) = p.padded L B (values c) := by
  funext x y
  rw [entries,pad,padded]
  cases p.lookup L x <;> cases p.lookup B y
  · exact (shrink_exact _ _).trans (transporter_exact _ _ _ _)
  all_goals rfl

theorem pad_small (hc : Small s c) : SmallCells s (p.pad S L B c) := by
  intro x y
  unfold pad
  split
  · exact hc _ _
  · exact shrink_compact S.base _
  · exact fun _ h => by contradiction

theorem pad_compatible (hc : Rectangle (values c)) (hm : Moves L B (values c) M) :
    Compatible p.action (entries (p.pad S L B c)) := by
  rw [p.pad_values S]
  exact p.compatible L B _ hc hm

theorem pad_exact (hl : L.Distinct M) (hl' : L.Common K) (hr : B.Distinct M) (hr' : B.Common K)
    (hm : Moves L B (values c) M) :
    Matches p.action (entries (p.pad S L B c)) = Match L B (values c) := by
  rw [p.pad_values S]
  exact p.exact L B _ hl hl' hr hr' hm

end Point

end GI.Tables.Label
