module

public import GIReduce.Vector.Weights.Plan

@[expose] public section

/-!
# The covering roster of one weighted state

A row is the union of a translate of the selected seed with one short
support. The control of the group potential will apply to every row,
regardless of which short support led to it.
-/

namespace GI.Position.Batches.Mixed.Vector

open GI.Tables GI.Selection GI.Primitive

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

abbrev level := z.N.focus W.e
abbrev active := same (z.N.width W.e) z.level
abbrev goal := target W.s.d z.level

def seed := z.T.seed W.A z.active z.goal
def roster := z.N.surround z.seed
abbrev p := z.roster.p

theorem level_spec : 0 < z.level ∧ z.level ≤ t := z.N.focus_bounds W.e W.positive z.widths

theorem level_bound : z.level ≤ 100000*W.s.r^2 := z.level_spec.2.trans W.scale

theorem goal_pos : 0 < z.goal := target_pos _ _

theorem active_stable : Selection.Stable z.N.positions ⊤ z.active :=
  z.N.same_stable W.e _

theorem seed_spec :
    min z.goal z.active.card ≤ z.seed.card ∧ z.seed.card ≤ 2*z.goal :=
  z.T.seed_card W.A z.active z.goal z.goal_pos

theorem seed_class {H : Finset z.N.X}
    (hh : H ∈ images (Subset.action z.N.positions) ⊤ z.seed) : H ⊆ z.active := by
  obtain ⟨g,hg,rfl⟩ := (mem_images _ _ _ _).mp hh
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (Subset.mem_act _).mp hx
  have he := Subset.act_mem z.N.positions (z.T.seed_subset W.A z.active z.goal hy) g
  rwa [z.active_stable g hg] at he

theorem parts {B : Finset z.N.X} (hb : B ∈ z.p.points) :
    ∃ H ∈ images (Subset.action z.N.positions) ⊤ z.seed,
      H ⊆ B ∧ H ⊆ z.active ∧ H.card = z.seed.card ∧ B.card ≤ z.seed.card+t := by
  obtain ⟨H,hH,hi,hc,he⟩ := z.N.surrounds z.seed hb
  exact ⟨H,hH,hi,z.seed_class hH,he,hc⟩

theorem row_size {B : Finset z.N.X} (hb : B ∈ z.p.points) : B.card ≤ z.seed.card+t := by
  obtain ⟨_,_,_,_,_,h⟩ := z.parts hb
  exact h

theorem row_count :
    z.p.points.length ≤ volume (Subset.action z.N.positions) ⊤ z.seed * (z.N.degree+1)^t :=
  z.N.surround_count z.seed

theorem seed_pos (i : z.p.Index) : z.active.Nonempty := by
  have h := Finset.card_pos.mpr (z.roster.active _ (z.p.atRow_mem i))
  exact z.N.focused W.e (h.trans_le (Finset.card_le_univ _))

end State
end GI.Position.Batches.Mixed.Vector
