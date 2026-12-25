module

public import GIReduce.Bound.Height.AlignedTables.Projected

@[expose] public section

/-!
# Coarsening source rows by the selected links

Before reading the main quotients, keep one common original lift
for every class of related rows. This yields a genuine numbered
independent cover without changing the point action.
-/

namespace GI.Faithful.Linked.Presented

open GI.Height GI.Height.Alignment

variable {G Q : Type} [Group G] [Group Q] [Finite G]
    {d m s k n : ℕ} {x : Presented d m s k n G Q} {Φ : ℝ}

structure Classes (S : Schedule x.P Φ) where
  cuts : x.Cuts
  detected : cuts.Detected
  flags : ∀ i, cuts.select i = true ↔ S.links.Selected i
  removed : ∀ i, S.links.Selected i → cuts.removed i = S.links.W i
  labels : Names k
  related : ∀ i j, labels.same i j = true ↔ S.links.Related i j

namespace Classes

variable {S : Schedule x.P Φ} (D : Classes S)

theorem together (i j : Fin k) :
    D.labels.name i = D.labels.name j ↔ S.links.Related i j :=
  (D.labels.name_iff _ _).trans (D.related _ _)

theorem invariant : D.labels.Invariant x.P.rows := by
  intro q i j h
  obtain ⟨g,rfl⟩ := x.P.onto q
  exact (D.related _ _).mpr (((S.transport g).related i j).mpr ((D.related _ _).mp h))

def joined : Presented d m s k n G Q where
  projection := {
    top := x.P.top
    onto := x.P.onto
    points := x.P.points
    rows := D.invariant.action
    owner p := D.labels.name (x.P.owner p)
    moves g p := by rw [x.P.moves,D.invariant.action_name]
  }
  cover := x.cover
  faithful := x.faithful
  generators := x.generators
  generated := x.generated
  numbered := x.numbered
  bounded := x.bounded

theorem inside : D.joined.P.hull ≤ x.P.hull := by
  intro z hz i
  obtain ⟨g,hg,he⟩ := hz (D.labels.name i)
  exact ⟨g,hg,fun p hp => he p (congrArg D.labels.name hp)⟩

def includeHull : D.joined.P.hull →* x.P.hull := Subgroup.inclusion D.inside

def includeKernel : D.joined.P.read.ker →* x.P.read.ker :=
  (D.includeHull.comp D.joined.P.read.ker.subtype).codRestrict _ (fun y => y.property)

theorem simultaneous (y : D.joined.P.read.ker) (i : Fin k) :
    ∃ z : x.P.top.ker, ∀ j, S.links.Related i j →
      Copies.rows x.P (D.includeKernel y) j = x.P.original.coordinate j z := by
  obtain ⟨g,hg,he⟩ := D.joined.P.replay y.val (D.labels.name i)
  let z : x.P.top.ker := ⟨g,hg.trans y.property⟩
  refine ⟨z,fun j hj => ?_⟩
  rw [← Copies.prior]
  apply (x.P.rows_equal _ _ _).mpr
  intro p hp
  exact (he p ((congrArg D.labels.name hp).trans ((D.together i j).mpr hj).symm)).symm

theorem compatible (y : D.joined.P.read.ker) : D.includeKernel y ∈ S.compatible := by
  intro i hi j he
  obtain ⟨z,hz⟩ := D.simultaneous y i
  exact ⟨z,congrArg (mainMap _) (hz i (.inl rfl)).symm,
    congrArg (mainMap _) (hz j (.inr ⟨hi,he.symm⟩)).symm⟩

theorem expanded (g : D.joined.P.hull) : D.includeHull g ∈ S.expanded := by
  obtain ⟨a,ha⟩ := x.P.onto (D.joined.P.read g)
  apply (S.discrepancy_iff _ a ha).mpr
  exact D.compatible (Copies.discrepancy D.joined.P g a ha)

variable [DecidableEq G]

noncomputable def panel : Panel D.cuts.window D.joined.P.hull :=
  D.cuts.panel.along D.includeHull D.joined.P.read_onto

theorem main_iff (i : Fin k) (hi : S.links.Selected i) (y : D.joined.P.read.ker) :
    D.panel.Silent i y.val ↔
      mainMap (S.links.W i) (Copies.rows x.P (D.includeKernel y) i) = 1 := by
  have h := D.cuts.silent D.detected i (D.includeKernel y)
  rw [D.removed i hi] at h
  exact h.trans (QuotientGroup.eq_one_iff _).symm

theorem same (i j : Fin k) (h : S.links.Related i j) : D.panel.Same i j := by
  rcases h with rfl|⟨hi,he⟩
  · exact fun _ _ => Iff.rfl
  intro g hg
  let y : D.joined.P.read.ker := ⟨g,hg⟩
  obtain ⟨z,hz⟩ := D.simultaneous y i
  change D.panel.Silent i y.val ↔ D.panel.Silent j y.val
  rw [D.main_iff i hi,D.main_iff j (hi.transfer he.symm),hz i (.inl rfl),
    hz j (.inr ⟨hi,he⟩)]
  exact (SetLike.ext_iff.mp he z).symm

end Classes
end GI.Faithful.Linked.Presented
