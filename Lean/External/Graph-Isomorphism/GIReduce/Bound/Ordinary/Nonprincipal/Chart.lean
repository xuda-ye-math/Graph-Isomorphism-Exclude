module

public import GIReduce.Bound.Ordinary.Nonprincipal.Routes
public import GIReduce.Abelian.Types.RowsRequest

@[expose] public section

/-!
# A faithful permutation image of the enlarged affine group

Keep the available top on its own domain. Add the orbit labels and
one copy of the local permutation domain for every label. Exactly the
invisible tuples are killed. The chart therefore has no additional
denominator to generate when pulling a preliminary answer back.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal]

open GI.Abelian.Types GI.Abelian.Preliminary

variable (O : w.Orbit s) {Q : Type} [Group Q] (t : Projection (listGroup s) Q)
    {m : ℕ} (σ : Q →* Equiv.Perm (Fin m))

def orbitChartDegree (m : ℕ) :=
  m + ((w.orbitLayer s).count + (w.orbitLayer s).count * w.orbitWidth s O)

def orbitEncodeBlocks : w.OrbitBlocks s O →*
    Equiv.Perm (Fin ((w.orbitLayer s).count + (w.orbitLayer s).count * w.orbitWidth s O)) :=
  Wreath.numbered _ (MonoidHom.id _)

theorem orbitEncodeBlocks_injective : Function.Injective (w.orbitEncodeBlocks s O) :=
  Wreath.numbered_injective _ _ Function.injective_id

def orbitPacking : Q × w.OrbitBlocks s O →* Equiv.Perm (Fin (w.orbitChartDegree s O m)) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp (σ.prodMap (w.orbitEncodeBlocks s O)))

theorem orbitPacking_injective (hσ : Function.Injective σ) :
    Function.Injective (w.orbitPacking s O σ) := by
  intro a b he
  have h := Equiv.Perm.sumCongrHom_injective (finSumFinEquiv.permCongrHom.injective he)
  exact Prod.ext (hσ (congrArg Prod.fst h)) (w.orbitEncodeBlocks_injective s O (congrArg Prod.snd h))

def orbitChart : (w.orbitMatrix s t).group →* Equiv.Perm (Fin (w.orbitChartDegree s O m)) :=
  (w.orbitPacking s O σ).comp ((w.orbitMatrix s t).outer.prod (w.orbitBlocks s O t))

variable (hσ : Function.Injective σ) (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

include hσ in
theorem orbitChart_iff (z : (w.orbitMatrix s t).group) :
    z ∈ (w.orbitChart s O t σ).ker ↔
      (w.orbitMatrix s t).outer z = 1 ∧ w.orbitBlocks s O t z = 1 := by
  rw [orbitChart,MonoidHom.ker_comp_of_injective _ _ (w.orbitPacking_injective s O σ hσ),
    MonoidHom.mem_ker]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

include hσ in
theorem orbitChart_kernel :
    (w.orbitChart s O t σ).ker = (w.orbitFactors s t hs hn).denote.ker := by
  let S := w.orbitMatrix s t
  let A := w.orbitFactors s t hs hn
  have he (f : w.Orbit s → listGroup s) :
      S.separately f ∈ (w.orbitChart s O t σ).ker ↔ S.separately f ∈ A.denominator := by
    rw [w.orbitChart_iff s O t σ hσ,S.separately_outer,and_iff_right rfl,
      w.orbitBlocks_kernel s O t hs hn,A.invisible]
    exact forall_congr' fun i => by
      change f i ∈ (w.orbitGamma s i).ker ↔ f i ∈ (w.orbitGamma s i).rangeRestrict.ker
      rw [MonoidHom.ker_rangeRestrict]
  rw [A.denote_kernel]
  apply le_antisymm
  · intro z hz
    obtain ⟨f,rfl⟩ := S.separately_range.ge (show z ∈ S.outer.ker from
      (w.orbitChart_iff s O t σ hσ z).mp hz |>.1)
    exact (he f).mp hz
  · intro z hz
    obtain ⟨f,rfl⟩ := S.separately_range.ge (A.inside hz)
    exact (he f).mpr hz

noncomputable def orbitDenote (hσ : Function.Injective σ) :
    (w.orbitChart s O t σ).range →* (w.orbitFactors s t hs hn).Ambient :=
  chartDenote _ _ (w.orbitChart_kernel s O t σ hσ hs hn).le

theorem orbitDenote_kernel : (w.orbitDenote s O t σ hs hn hσ).ker = ⊥ := by
  rw [orbitDenote,chartDenote_ker,← w.orbitChart_kernel s O t σ hσ hs hn,
    Subgroup.map_eq_bot_iff,MonoidHom.ker_rangeRestrict]

theorem orbitDenote_bijective : Function.Bijective (w.orbitDenote s O t σ hs hn hσ) := by
  refine ⟨(MonoidHom.ker_eq_bot_iff _).mp (w.orbitDenote_kernel s O t σ hσ hs hn),?_⟩
  intro y
  obtain ⟨z,rfl⟩ := (w.orbitFactors s t hs hn).denote_onto y
  exact ⟨(w.orbitChart s O t σ).rangeRestrict z,chartDenote_apply _ _ _ _⟩

theorem orbitChartDegree_eq :
    w.orbitChartDegree s O m = m + ((w.orbitLayer s).count + w.points.length * w.orbitSize s O) := by
  rw [orbitChartDegree,orbitWidth,← mul_assoc,w.orbit_position_count]

include hs hn in
theorem orbitChartDegree_bound {a : ℕ} (h : Simple.ExceptionalOrder.{0} d a) :
    w.orbitChartDegree s O m ≤ m + (N.dimension +
      N.dimension * (Scales.mk d).P ^ Simple.sparseExponent a 0) := by
  rw [w.orbitChartDegree_eq]
  exact Nat.add_le_add_left (Nat.add_le_add (w.orbit_count s hs hn)
    (Nat.mul_le_mul (w.row_bound hs hn) (w.orbitSize_bound s O h))) _

end GI.Vector.Affine.Job.Seed
