module

public import GIReduce.Abelian.Types.Ordinary.Table
public import GIReduce.Abelian.Types.LocalCost
public import GIReduce.Bound.Ordinary.Nonprincipal.Units

@[expose] public section

/-!
# Uniform principal packet lengths on the elementary cover

The original chart is used only to shorten compared cells and to
recover the answer. The actual number of copied points is bounded
by the number of labels times the old degree.
-/

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types
open GI.Vector.Affine.Frame.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)

open GI.Bound GI.Tables GI.FiniteAlgebra.Transport

def linearCounts : OrbitSolver.Counts where
  cover := Fintype.card (GI.Faithful.Layer.Pair (j.single hd).points)
  top := F.degree
  rows := (q.typeList F).length
  gens := q.leaf.frame.gens.length
  kernel := (q.gamma F).length
  chart := (q.principalChart F hu ha).width

def LinearFits (t : q.PrincipalRequest F hu ha) : Prop :=
  t.first.length ≤ (q.linearCounts F hu ha).left ∧
  t.second.generators.length ≤ (q.linearCounts F hu ha).right

theorem linear_width :
    (q.principalChart F hu ha).width ≤ F.degree + (q.typeList F).length * j.degree := by
  have := finite_index q.leaf.frame.action (q.Γ F)
  rw [q.principal_width,q.type_count]
  apply Nat.add_le_add_left
  have h := Nat.card_le_card_of_injective _ (q.localPoints F hu ha).forget_injective
  rwa [Nat.card_prod,Nat.card_fin] at h

theorem linear_count_bound :
    (q.linearCounts F hu ha).width ≤ Available.extent.eval (Scales.mk d).P j.measure := by
  let n := (j.single hd).measure
  have h₂ : 2 ≤ n := (by decide : 2 ≤ 16).trans q.leaf.size.large
  have hd' : j.degree ≤ n := by
    have he := (j.single hd).degree_le
    change j.degree + 1 + 2 ≤ n at he
    omega
  have hs := F.degree_le.trans hd'
  have hr : (q.typeList F).length ≤ n^6 :=
    (count_le q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive).trans q.leaf.size.dimension
  have hc := (q.linear_width F hu ha).trans
    (Size.plus h₂ (Size.one hs) (Size.mul hr (Size.one hd')))
  have hm := Nat.le_self_pow (by decide : 12 ≠ 0) n
  rw [Available.extent,Monomial.eval,pow_zero,one_mul,pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left (j.single_size hd) 12)
  exact max_le (q.leaf.size.large.trans hm)
    (max_le (Size.up h₂ q.leaf.size.degree (by decide)) (max_le (hs.trans hm)
      (max_le (Size.up h₂ hr (by decide)) (max_le q.leaf.size.gens
        (max_le (q.gamma_length F) (Size.up h₂ hc (by decide)))))))

theorem linear_request_bound (t : q.PrincipalRequest F hu ha) (h : q.LinearFits F hu ha t) :
    t.first.length ≤ (Available.extent.eval (Scales.mk d).P j.measure)^8 ∧
    t.second.generators.length ≤ (Available.extent.eval (Scales.mk d).P j.measure)^7 := by
  obtain ⟨hr,hl,_⟩ := (q.linearCounts F hu ha).lists
  have hw := q.linear_count_bound F hu ha
  exact ⟨h.1.trans (hl.trans (Nat.pow_le_pow_left hw _)),
    h.2.trans (hr.trans (Nat.pow_le_pow_left hw _))⟩

variable (x : q.leaf.frame.V) (g : q.LinearReplies F hu ha)

theorem linear_local : (q.runLinear F hu ha he x).localCost g = 0 := by
  rw [runLinear,Query.localCost_bind,principal_local,Query.localCost]

theorem linear_fits (hg : ∀ I, Compact F.degree (g (.table I)))
    (t : q.LinearTicket F hu ha) (ht : t ∈ (q.runLinear F hu ha he x).requests g) :
    Fits q.leaf.frame (q.gamma F) q.leaf.simple q.leaf.positive
      (q.orbitProjection F) (q.principalChart F hu ha) F.degree t := by
  rw [q.linear_trace] at ht
  exact principal_fits _ _ _ _ _ _ _ _ _ _ hg t ht

end GI.Faithful.Ordinary.Elementary.Task
