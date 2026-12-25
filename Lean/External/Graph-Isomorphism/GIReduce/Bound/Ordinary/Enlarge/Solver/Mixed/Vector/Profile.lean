module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Support
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Attachment
public import GIReduce.Abelian.Types.Ordinary.Lengths

@[expose] public section

/-!
# Three profiles of an active principal equation

Both vector questions keep the actual paired permutation cover.
Only the local supporting sites contribute to a subsequent copy.
The comparison uses the stabilizer top. The denominator probe
has trivial top. The preliminary state uses the actual chart.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types GI.Abelian.Preliminary
open GI.Faithful.Ordinary.Frame.Mixed
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k A : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F)

attribute [local instance] typeFintype

abbrev compareTop (a : q.Label F) := ((q.top F).comp (stabilizer a).subtype).range

def compareState (a : q.Label F) :=
  Vector.state (q.TypeGroup F a) (q.compareTop F a) (B.characteristic U) (degree a)
    (Nat.card ((q.localPoints F hu ha).Site a)) (q.linearCounts F hu ha).cover F.degree

def probeState (a : q.Label F) :=
  Vector.state (q.TypeGroup F a) Unit (B.characteristic U) (degree a)
    (Nat.card ((q.localPoints F hu ha).Site a)) (q.linearCounts F hu ha).cover F.degree

def preliminaryState :=
  GI.Abelian.Preliminary.state (q.TypeGroup F) (q.typeWeight F) (q.top F).range
    (q.multiplicity F ha (q.baseType F) * F.slotWidth) (q.principalChart F hu ha).width F.degree

theorem compare_mass (a : q.Label F) :
    (q.compareState F hu ha a).mass = q.vectorMass F := q.common_mass F a

theorem probe_mass (a : q.Label F) :
    (q.probeState F hu ha a).mass = q.vectorMass F := q.common_mass F a

theorem preliminary_mass :
    (q.preliminaryState F hu ha).mass = q.principalMass F := q.total_mass F

include hu ha in
theorem active_degree : 0 < j.degree := by
  have hm := q.supported_budget F hu ha (q.baseType F)
  have hp := Nat.mul_pos (q.multiplicity_pos F ha (q.baseType F)) (q.principal_pos F)
  have h := F.taskMass_degree
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he] at h
  omega

theorem linear_cover : (q.linearCounts F hu ha).cover ≤ 4*j.degree := by
  change Fintype.card (Pair (j.single hd).points) ≤ _
  rw [pair_card]
  change 1+1*j.degree+(1+1*j.degree) ≤ _
  have := q.active_degree F hu ha
  omega

theorem compare_log (he : F.Exact) (a : q.Label F) :
    (q.compareState F hu ha a).topLog ≤ F.topLog := by
  have h : q.compareTop F a ≤ (q.top F).range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  exact (Nat.clog_mono_right _ (Nat.card_le_card_of_injective _
    (Subgroup.inclusion_injective h))).trans (q.top_size F he)

theorem probe_log (a : q.Label F) : (q.probeState F hu ha a).topLog = 0 := by
  change Nat.clog 2 (Nat.card Unit) = 0
  simp

include hu ha in
theorem type_log (a : q.Label F) : Nat.clog 2 (Nat.card (q.TypeGroup F a)) ≤ F.maxLog := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (q.weight F ha a 1).1
  exact (Nat.clog_mono_right _ (q.image_strict F a i (q.occurs F ha a hu i hi)).le).trans
    (F.local_le i)

theorem preliminary_local : (q.preliminaryState F hu ha).localLog ≤ F.maxLog :=
  (show localBits (q.TypeGroup F) ≤ F.maxLog by
    apply Finset.sup_le
    exact fun a _ => q.type_log F hu ha a)

end GI.Faithful.Ordinary.Elementary.Task
