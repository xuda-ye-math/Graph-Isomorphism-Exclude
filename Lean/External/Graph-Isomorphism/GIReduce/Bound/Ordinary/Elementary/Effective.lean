module

public import GIReduce.Bound.Ordinary.Elementary.Directions
public import GIReduce.Bound.Ordinary.Elementary.Component
public import GIReduce.Abelian.Types.Supporters

@[expose] public section

/-!
# A computed list of supporting slots

The spanning lists of local differences need no subgroup intersection
oracle. They suffice for the type support test on the top kernel.
Every positive test on the smaller space is also a positive test on
the full local piece.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (ha : ¬ q.topOnly F)

abbrev moved (i : Fin F.m) : Submodule (ZMod (B.characteristic U)) q.entry.frame.V :=
  Slots.moved (v := v) F B U i

theorem moved_slot (i : Fin F.m) (g : q.leaf.frame.G) :
    (q.moved F i).map (q.leaf.source.ambient.act g) =
      q.moved F ((q.slots F).act i g) :=
  Slots.moved_eq (v := v) F B U q.entry.above i (q.first g)

theorem moved_stable (i : Fin F.m) :
    StableOn q.leaf.source.ambient (q.Γ F) (q.moved F i) := by
  intro g hg x hx
  have he := (q.moved_slot F i g).le (Submodule.mem_map_of_mem hx)
  have hi : F.slots (q.first g) = 1 := F.trivial (q.kernel_mem F ⟨g,hg⟩)
  change _ ∈ q.moved F ((F.slots (q.first g))⁻¹ i) at he
  rwa [hi,inv_one,Equiv.Perm.one_apply] at he

def effective : GI.Abelian.Types.Layer q.leaf.source.ambient q.leaf.frame.action
    (q.Γ F) (Fin F.m) :=
  q.leaf.source.layer _ q.leaf.simple (q.local_active F ha).2 (q.moved F) (q.slots F)
    (q.moved_stable F) (q.moved_slot F) (fun g hg x =>
      Slots.all_moved (v := v) F B U q.entry.above (q.asKernel F ⟨g,hg⟩) x)

def rows : (q.effective F ha).Rows where
  xs i := Slots.rows (v := v) F B U i
  spans _ := rfl

theorem rows_length (i : Fin F.m) : ((q.rows F ha).xs i).length ≤ j.measure^4 :=
  Slots.row_bound (v := v) F B U i

variable (a : q.Label F)

def supporters :=
  (q.effective F ha).supporters q.entry.frame.coords q.leaf.frame.coords (q.rows F ha) a

theorem chosen (i : Fin F.m) :
    i ∈ q.supporters F ha a ↔ Occurs q.leaf.source.ambient (q.moved F i) a :=
  (q.effective F ha).mem_supporters _ _ _ (semisimple_normal q.leaf.simple _) _ _

theorem occurs (hu : U.group ≤ F.kernel) (i : Fin F.m) (hi : i ∈ q.supporters F ha a) :
    Occurs q.leaf.source.ambient (q.Piece F i) a :=
  ((q.chosen F ha a i).mp hi).mono (Slots.moved_le (v := v) F B U q.entry.above hu i)

theorem weight (w : ℕ) :
    0 < (q.supporters F ha a).card ∧
    (q.supporters F ha a).card * Nat.card (q.Label F) * degree a * w ≤
      ∑ i, Module.finrank (ZMod (B.characteristic U)) (q.moved F i) * w :=
  (q.effective F ha).count_weight _ _ _ q.leaf.simple a w

theorem moved_support (i : Fin F.m) (g : q.leaf.frame.G) :
    i ∈ q.supporters F ha a ↔
      (q.slots F).act i g ∈ q.supporters F ha ((GI.Abelian.Types.action q.leaf.frame.action (q.Γ F)).act a g) :=
  (q.effective F ha).mem_move _ _ _ q.leaf.simple a i g

end GI.Faithful.Ordinary.Elementary.Task
