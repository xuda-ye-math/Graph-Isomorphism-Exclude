module

public import GIReduce.Table.Fixed.Merge.ShortCost

@[expose] public section

/-!
# A merge from representatives of the child action

Each lifted permutation selects one cell for every child. Take their
intersection by single-block questions and combine the resulting cosets.
The alignment is already included in the selected cells. Only the
stabilizer image needs to be enumerated.
-/

namespace GI.Tables.Fixed.Scope

open GI.Faithful

variable {G H : Type} [Group G] [Group H] {s d n m : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    (p : Layer ρ σ) (a : Fin m) (c : Cells H n) (u : H) (l : List (σ.stabilizer a))

def listed : Cmd R r t (Answer H) :=
  S.gather fun i : Fin l.length => S.impose r t hd (p.selected a c u (l.get i))

variable (f : Replies R r t)

theorem listed_exact (hc : Compatible ρ (entries c))
    (hl : Image.Covers (p.children a).action l)
    (h : Valid f (S.listed r t hd p a c u l)) :
    Exact ((S.listed r t hd p a c u l).run f) (p.table (entries c) a (σ.act a u)) := by
  have he : (⋃ i, p.branch a (entries c) u (l.get i)) = p.table (entries c) a (σ.act a u) := by
    rw [← p.branches a _ u hc hl]
    ext g
    rw [Set.mem_iUnion, Set.mem_iUnion₂]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, List.get_mem _ i, hi⟩, fun ⟨z,hz,hg⟩ => by
      obtain ⟨i,rfl⟩ := List.get_of_mem hz
      exact ⟨i, hg⟩⟩
  rw [← he]
  apply S.gather_exact _ f _ (he.symm ▸ (p.compatible hc).ternary.entry _ _) _ h
  intro i hi
  rw [← p.selected_all]
  exact S.impose_exact _ _ _ _ _ hi

theorem listed_compact : Compact s ((S.listed r t hd p a c u l).run f) :=
  S.gather_compact _ f

def listedLimits (s n v : ℕ) : Query.Limits :=
  let N := t.measure R
  let fee := N ^ r.operation
  ⟨v * (s ^ 2 + 1) * fee + v *
      ((n + 2) * (s ^ 2 + 1) * fee + (n + 2) * N ^ (15 + r.operation)),
    v * (n + 1), N ^ 13⟩

theorem listed_within (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (S.listed r t hd p a c u l)
      (listedLimits (R := R) r t s n l.length) := by
  let N := t.measure R
  apply S.gather_within (b := ⟨(n + 2) * (s ^ 2 + 1) * N ^ r.operation +
    (n + 2) * N ^ (15 + r.operation), n + 1, N ^ 13⟩)
  intro i
  have he := p.selected_length a c u (l.get i)
  have hl := Nat.add_le_add_right he 2
  apply Charges.raise
    (S.impose_within _ _ _ _ _ (p.selected_compact a c u hc _))
  · exact Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)) (Nat.mul_le_mul_right _ hl)
  · exact Nat.add_le_add_right he _
  · exact le_rfl

end GI.Tables.Fixed.Scope
