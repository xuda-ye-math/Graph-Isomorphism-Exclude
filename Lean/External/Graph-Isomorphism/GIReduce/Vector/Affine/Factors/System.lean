module

public import GIReduce.Vector.Affine.Factors.Lift

@[expose] public section

/-!
# The visible section embeds in the bounded linear image

The section kernel on the upper subgroup is exactly the silent
denominator. Distinct lifted factors centralize each other after
projection. These are the structural inputs to the affine table.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

theorem kernel : w.U ⊓ N.action.left.ker = w.B := by
  have hl : w.B ≤ w.U ⊓ N.action.left.ker :=
    le_inf w.chief.strict.le fun g hg => (N.action.left_eq_one g).mpr (w.silent.1 g hg)
  exact (w.chief.gap _ inferInstance hl inf_le_left).resolve_right fun he =>
    w.active (fun g hg => (N.action.left_eq_one g).mp ((he.ge hg).2))

abbrev linear : w.U →* N.action.left.range := N.action.left.rangeRestrict.comp w.U.subtype

theorem kernel_eq : w.linear.ker = w.project.ker := by
  rw [w.projection_ker]
  ext g
  change N.action.left.rangeRestrict g.val = 1 ↔ g.val ∈ w.B
  rw [← w.kernel,mem_inf,and_iff_right g.property]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem bounded : GammaHat d w.S := by
  let e := ((QuotientGroup.quotientKerEquivRange w.linear).symm.trans
    (QuotientGroup.quotientMulEquivOfEq w.kernel_eq)).trans
      (QuotientGroup.quotientKerEquivOfSurjective w.project w.onto)
  exact GammaHat.of_surjective e.toMonoidHom e.surjective (N.bounded.subgroup _)

theorem bounded_factor (i : w.Index) : GammaHat d (w.factor i) := w.bounded.subgroup _

theorem embeds (i : w.Index) : EmbedsSym d (w.factor i) := (w.bounded_factor i).simple

theorem centralizes {i j : w.Index} (h : i ≠ j) :
    w.image i ≤ Subgroup.centralizer (w.image j : Set (N.G ⧸ w.B)) := by
  rintro _ ⟨a,ha,rfl⟩
  apply mem_centralizer_iff.mpr
  rintro _ ⟨b,hb,rfl⟩
  have hc := (w.factor_minimal i).distinct_centralize (w.factor_minimal j)
    (fun he => h (w.injective he))
  exact congrArg Subtype.val (mem_centralizer_iff.mp (hc ha) _ hb)

theorem rest_comm (i : w.Index) : CommuteOn N.action x.f (w.lift i) (rest w.lift i) := by
  have hl : rest w.lift i ≤ (Subgroup.centralizer (w.image i : Set _)).comap w.q :=
    iSup₂_le fun j hj => comap_mono (w.centralizes hj)
  apply w.silent.commutes x.cocycle
  intro a ha b hb
  exact mem_centralizer_iff.mp (hl hb) _ ha

variable [DecidableEq P]

def system : System N.action x.f w.U w.Index where
  A := w.lift
  together := w.together
  normalized := w.normalized
  comm := w.rest_comm
  labels := w.labels
  moves := w.moves
  transitive i j := ⟨w.send i j,w.send_spec _ _⟩

theorem table_compatible : Compatible w.labels (w.system.table x.target) :=
  w.system.compatible x.target x.cocycle

theorem table_exact (hs : N.action.Simple) :
    Matches w.labels (w.system.table x.target) = x.solutions :=
  w.system.table_matches x.target (noFixed hs w.active)

end GI.Vector.Affine.Job.Seed
