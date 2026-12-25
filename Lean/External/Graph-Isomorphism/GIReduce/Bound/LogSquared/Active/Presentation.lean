module

public import GIReduce.Bound.LogSquared.Active.Read

@[expose] public section

/-!
# Independent marked copies generate the entire kernel
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Active
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Abelian.Types GI.Height GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage
variable (ha : ¬ q.task.topOnly F)
    (hi : q.Inside (F.partSlice (some false)) F.leftover) (main : GI.CFSG)

open GI.Abelian.Preliminary GI.Vector.Affine GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable (z : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (r : Mark q z)
def roots :=
  ((z.orbitMatrix (q.task.gamma F) (q.task.orbitProjection F)).insertAll (List.finRange _)
    (fun _ => asMembers (q.task.Γ F) (q.task.gamma F) rfl)).map (shortMap q z r).rangeRestrict

theorem roots_length : (roots q z r).length =
    (z.orbitLayer (q.task.gamma F)).count * (q.task.gamma F).length := by
  simp only [roots,Projection.Rows.insertAll,List.length_map,List.length_flatMap,
    asMembers,List.length_attach,List.map_const',List.sum_replicate,List.length_finRange,
    smul_eq_mul]

theorem read_apply (a : (z.orbitMatrix (q.task.gamma F) (q.task.orbitProjection F)).group) :
    readTop q z r ((shortMap q z r).rangeRestrict a) = (z.orbitMatrix (q.task.gamma F) (q.task.orbitProjection F)).outer a :=
  ChartAnswer.readTop_apply (z.orbitMatrix (q.task.gamma F) (q.task.orbitProjection F)).outer (shortMap q z r) _ _ _ _ _ a

theorem roots_generated : listGroup (roots q z r) = (readTop q z r).ker := by
  let S := z.orbitMatrix (q.task.gamma F) (q.task.orbitProjection F)
  let k := asMembers (q.task.Γ F) (q.task.gamma F) rfl
  have hk : listGroup k = ⊤ := asMembers_generated _ _ _
  have hu : listGroup (S.insertAll (List.finRange _) (fun _ => k)) = S.outer.ker := by
    apply S.insert_eq _ List.mem_finRange _ _ le_rfl
    exact fun _ => iff_of_true (MonoidHom.mem_ker.mpr rfl) (fun _ => hk.ge (Subgroup.mem_top _))
  rw [roots,listGroup_map,hu]
  apply le_antisymm
  · rintro _ ⟨a,hz,rfl⟩
    rw [MonoidHom.mem_ker,read_apply q z r]
    exact hz
  intro y hy
  obtain ⟨a,rfl⟩ := (shortMap q z r).rangeRestrict_surjective y
  rw [MonoidHom.mem_ker,read_apply q z r] at hy
  exact ⟨a,hy,rfl⟩

def presentation : GI.Abelian.Preliminary.Cover.Chart (Cover q z r) (q.task.top F).range
    (q.task.OrbitRows F z) (degree q z r) where
  view := chartDomain _
  top := readTop q z r
  roots := roots q z r
  generated := roots_generated q z r
  invisible := []
  clip := keep q z r
  rows := List.finRange _
  complete := List.mem_finRange

theorem presentation_valid :
    (presentation q z r).Valid (interpret q z hn r) (q.task.orbitStructure F z hn).top
      (q.task.orbitStructure F z hn).product := by
  refine ⟨read_eq q z hn r,(interpret_bijective q z hn r).2,?_,keeps q z hn r⟩
  rw [(MonoidHom.ker_eq_bot_iff _).mpr (interpret_bijective q z hn r).1]
  change listGroup ([] : List (Cover q z r)) = ⊥
  simp [listGroup]

def chartLifts (y : Question q z r) :
    GI.Faithful.Lifts (presentation q z r).top y.left :=
  GI.Faithful.Lifts.compute (Cover q z r).subtype (q.task.top F).range.subtype
    (Cover q z r).subtype_injective (q.task.top F).range.subtype_injective (readTop q z r) y.first


end GI.LogSquared.Wide.Active
end
