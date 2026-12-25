module

public import GIReduce.Bound.Ordinary.Elementary.Differences
public import GIReduce.Bound.Ordinary.Elementary.Subquotient

@[expose] public section

/-!
# Every active simple leaf has supporting local slots

Conjugation on the original discrepancy restricts along the leaf
embedding. Its pieces are permuted by the initial slot action. The
actual top kernel has a computed list of generators. Each simple
type for that kernel is supported in at least one of these pieces.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F)

abbrev Γ := listGroup (q.gamma F)

abbrev Label := Index q.leaf.frame.action (q.Γ F)

def slots := RightAction.ofPerm (F.slots.comp q.first)

theorem kernel_mem (g : q.Γ F) : q.first g.val ∈ F.kernel := by
  apply F.via
  exact (q.gamma_generated F).le g.property

def asKernel : q.Γ F →* F.kernel :=
  (q.first.comp (q.Γ F).subtype).codRestrict F.kernel (q.kernel_mem F)

theorem slot_move (i : Fin F.m) (g : q.leaf.frame.G) :
    (Slots.piece (v := v) F B U q.entry.above i).map (q.leaf.source.ambient.act g) =
      Slots.piece (v := v) F B U q.entry.above ((q.slots F).act i g) :=
  Slots.moves (v := v) F B U q.entry.above i (q.first g)

theorem slot_stable (i : Fin F.m) :
    StableOn q.leaf.source.ambient (q.Γ F) (Slots.piece (v := v) F B U q.entry.above i) :=
  fun g hg _ hx => Slots.stable (v := v) F B U q.entry.above i (q.asKernel F ⟨g,hg⟩) hx

include hu in
theorem local_difference (g : q.leaf.frame.G) (hg : g ∈ q.Γ F) (x : q.entry.frame.V) :
    q.leaf.source.ambient.act g x - x ∈ Slots.total (v := v) F B U q.entry.above :=
  Slots.difference (v := v) F B U q.entry.above hu (q.asKernel F ⟨g,hg⟩) x

def supportLayer : GI.Abelian.Types.Layer q.leaf.source.ambient
    q.leaf.frame.action (q.Γ F) (Fin F.m) :=
  q.leaf.source.layer _ q.leaf.simple (q.local_active F ha).2
    (Slots.piece (v := v) F B U q.entry.above) (q.slots F) (q.slot_stable F)
    (q.slot_move F) (q.local_difference F hu)

theorem has_support (a : q.Label F) : 0 < Nat.card ((q.supportLayer F hu ha).Support a) :=
  (q.supportLayer F hu ha).support_pos a

theorem support_charge (a : q.Label F) :
    Nat.card ((q.supportLayer F hu ha).Support a) * Nat.card (q.Label F) * degree a ≤
      ∑ i : Fin F.m, Module.finrank (ZMod (B.characteristic U))
        ((q.supportLayer F hu ha).piece i) :=
  (q.supportLayer F hu ha).charge q.leaf.simple a

end GI.Faithful.Ordinary.Elementary.Task
