module

public import GITheory.Table.Label.Columns
public import GIReduce.Table.Fixed.Joint.Large

@[expose] public section

/-!
# Two copies of a single column action

It suffices that elements of D fixing the active points belong to the
row stabilizer L. In the pair group, fixing both columns forces the
difference l⁻¹h into L. Since l is already in L, h fixes the row.
This avoids computing the translation coordinates of the pair action.
-/

namespace GI.Tables.Fixed.Joint

open GI.Tables.Label GI.Tables.Label.Columns

variable {H P : Type} [Group H] [Group P] {s d n m u a : ℕ}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {p : Layer ρ σ} {A : Finset (Fin n)}

def repeatPolicy (φ : Fin a → P →* H) (mode : Active p A d u) :
    Active (layer φ p) (active a A) d u :=
  match mode with
  | .standard (.listed ho) => .standard (.listed (by
      intro j
      obtain ⟨i,j,rfl⟩ := exists_tag j
      exact (local_order φ p i j).trans (ho j)))
  | .standard (.natural hp) => .standard (.natural (by
      intro j
      obtain ⟨i,j,rfl⟩ := exists_tag j
      exact (Columns.size φ p i j).trans (hp j)))
  | .mixed mode => .mixed (by
      intro j
      obtain ⟨i,j,rfl⟩ := exists_tag j
      rcases mode j with h | ⟨hs,ht⟩
      · exact Or.inl ((local_order φ p i j).trans h)
      exact Or.inr ⟨(Columns.size φ p i j).trans hs,(active_count φ p A i j).trans ht⟩)
  | .letters hs ht => .letters (by
      intro j
      obtain ⟨i,j,rfl⟩ := exists_tag j
      exact (Columns.size φ p i j).trans (hs j)) (by
      intro j
      obtain ⟨i,j,rfl⟩ := exists_tag j
      exact (active_count φ p A i j).trans (ht j))

structure Column (x : Section d s H) where
  n : ℕ
  points : RightAction x.acting (Fin n)
  m : ℕ
  parents : RightAction x.acting (Fin m)
  layer : Layer points parents
  active : Finset (Fin n)
  width : ℕ
  mode : Active layer active d width
  positive : 1 ≤ active.card
  stable : Preserves points x.L active
  detect : x.D ⊓ points.atPoints active ≤ x.L

namespace Column

variable (x : Section d s H)

def projection (i : Fin 2) : x.pairs →* x.acting :=
  if i = 0 then x.extension.first else x.L.subtype.comp (Pair.second x.D x.L)

theorem first (g : x.pairs) : projection x 0 g = g.val.1 := rfl

theorem second (g : x.pairs) : projection x 1 g = g.val.2 := rfl

variable {x} (z : Column x)

def both := copies (projection x) z.points

def marked := Columns.active 2 z.active

theorem positive_both : 1 ≤ z.marked.card := by
  obtain ⟨y,hy⟩ := Finset.card_pos.mp z.positive
  apply Finset.card_pos.mpr
  refine ⟨tag (0 : Fin 2) y,(mem_active _ _).mpr ?_⟩
  rwa [point_tag]

theorem stable_both :
    Preserves z.both ((x.action.comap x.extension.first).stabilizer x.origin) z.marked := by
  apply preserves_of_act
  intro g hg y hy
  obtain ⟨i,y,rfl⟩ := exists_tag y
  have he : projection x i g ∈ x.L := by
    unfold projection
    split
    · exact hg
    · exact (Pair.second x.D x.L g).property
  rw [marked,mem_active,point_tag] at hy
  rw [both,marked,mem_active,act,point_tag]
  exact z.stable.act_mem hy he

theorem fixed_both (g : x.pairs) (hg : g ∈ z.both.atPoints z.marked) (i : Fin 2) :
    projection x i g ∈ z.points.atPoints z.active := by
  rw [z.points.mem_atPoints]
  intro y hy
  have h : tag i y ∈ z.marked := (mem_active _ _).mpr (by rwa [point_tag])
  have he := (z.both.mem_atPoints _ _).mp hg _ h
  rw [both,act] at he
  exact tag_injective i he

theorem detect_both :
    z.both.atPoints z.marked ≤ (x.action.comap x.extension.first).stabilizer x.origin := by
  intro g hg
  have hl := (Pair.mem x.D x.L _).mp g.property
  have hh : g.val.2⁻¹ * g.val.1 ∈ z.points.atPoints z.active :=
    (z.points.atPoints z.active).mul_mem
      ((z.points.atPoints z.active).inv_mem (z.fixed_both g hg 1)) (z.fixed_both g hg 0)
  have he := x.L.mul_mem hl.1 (z.detect ⟨hl.2,hh⟩)
  rw [mul_inv_cancel_left] at he
  exact he

def labels : x.Labels where
  n := 2 * z.n
  points := z.both
  m := 2 * z.m
  parents := copies (projection x) z.parents
  layer := Columns.layer (projection x) z.layer
  active := z.marked
  width := z.width
  labels := ⟨repeatPolicy (projection x) z.mode,z.positive_both,z.stable_both,z.detect_both⟩

end Column

end GI.Tables.Fixed.Joint
