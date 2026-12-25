module

public import GIReduce.Abelian.Types.Ordinary.Quartic.PrincipalLayout
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Quartic.Frame

@[expose] public section

/-!
# Geometry of the principal ordinary stage

The inherited slot set is available on every history. Validity of
the saved probe identifies its denominator when proving the two
action laws in the geometry certificate.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Bound GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

attribute [local instance] typeFintype typeDecidable

variable (b : Tables.Answer (q.Γ F))

theorem principal_geometry (hb : q.ProbeGood F hu ha b) :
    (q.principal_cut F hu ha he b hb).Geometry (q.principalLayout F hu ha he b) :=
  ⟨q.principal_view F hu ha he b,q.principal_top_width F hu ha,
    q.principal_linked F hu ha he b hb,q.type_nontrivial F ha⟩

theorem principal_packet (y : q.PrincipalRequest F hu ha) (hy : q.LinearFits F hu ha y) :
    let n := Available.extent.eval (Scales.mk d).P j.measure
    (q.principalChart F hu ha).width ≤ n ∧ (q.principalGenerators F hu ha).length ≤ n^3 ∧
      y.first.length ≤ n^8 ∧ y.second.generators.length ≤ n^7 := by
  obtain ⟨h₂,_,_,hr,hg,hk,hc⟩ := (q.linearCounts F hu ha).bounds
  have hn := q.linear_count_bound F hu ha
  rw [q.principal_generators_length]
  exact ⟨hc.trans hn,(Tables.Size.plus h₂ (Tables.Size.one hg)
    (Tables.Size.mul (Tables.Size.one hr) (Tables.Size.one hk))).trans
    (Nat.pow_le_pow_left hn _),q.linear_request_bound F hu ha y hy⟩

end GI.Faithful.Ordinary.Elementary.Task
