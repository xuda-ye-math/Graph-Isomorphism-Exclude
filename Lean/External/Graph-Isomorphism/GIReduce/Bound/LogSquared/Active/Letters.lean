module

public import GIReduce.Bound.LogSquared.Affine.Roster
public import GIReduce.Bound.LogSquared.Marks.Kernel

@[expose] public section

/-!
# A local alphabet computed only from the label stabilizer
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Marker
open GI.Vector.Affine GI.FiniteAlgebra Subgroup GI.Sift
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
    {i : w.Index} (z : Marker w i)
local instance imageDec (j : w.Index) : DecidableEq (w.image j) := w.imageEq j

def localAction (w : x.Seed) (i : w.Index) :
    RightAction (w.labels.stabilizer i) (w.image i) where
  act y g := w.conjugation i g⁻¹ y
  act_one y := by rw [inv_one,map_one]; rfl
  act_mul y g h := by rw [mul_inv_rev,map_mul]; rfl

def words := stages (localAction w i) z.element (w.localGens i) (d^ShortClass.degreePower)

theorem complete (g : w.labels.stabilizer i) :
    ∃ r ∈ z.words, (localAction w i).act z.element r = (localAction w i).act z.element g := by
  have h := z.short
  rw [← Nat.card_coe_set_eq] at h
  exact (mem_reached _ _ _).mp (reached_complete (localAction w i) z.element (w.localGens i)
    (Subtype.val : ShortClass.orbit z.element → _) (fun b _ => ⟨⟨_,w.conjugation i b⁻¹,rfl⟩,rfl⟩)
    _ h (show g ∈ listGroup (w.localGens i) from (w.localGens_eq i).symm ▸ mem_top _))

def letters : Tables.Roster (localAction w i) where
  points := z.words.map ((localAction w i).act z.element)
  distinct := stages_nodup _ _ _ _
  closed := by
    intro y hy g
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hy
    obtain ⟨t,ht,he⟩ := z.complete (r*g)
    exact List.mem_map.mpr ⟨t,ht,he.trans ((localAction w i).act_mul _ _ _)⟩

theorem mem (g : w.labels.stabilizer i) :
    (localAction w i).act z.element g ∈ z.letters.points :=
  List.mem_map.mpr (z.complete g)

theorem positive : 0 < z.letters.points.length := List.length_pos_of_mem (z.mem 1)

theorem size_le : z.letters.points.length ≤ d^ShortClass.degreePower := by
  rw [letters,List.length_map,words,← reached_card]
  have h := z.short
  rw [← Nat.card_coe_set_eq] at h
  exact (reached_bound _ _ _ (Subtype.val : ShortClass.orbit z.element → _)
    (fun b _ => ⟨⟨_,w.conjugation i b⁻¹,rfl⟩,rfl⟩) _).trans h

end GI.LogSquared.Affine.Marker
end
