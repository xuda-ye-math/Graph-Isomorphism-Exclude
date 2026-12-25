module

public import GIMachine.First.Atom.General.Task

@[expose] public section

/-!
# The denominator-orbit transition

Equality of the block kernel and the denominator ends the exposure.
Otherwise the stabilizer of the first point in the block kernel still
has nontrivial image. Removing the fixed point lowers the degree by one.
-/

noncomputable section

namespace GI.RAM.First.Atom.General.Query

open GI.Service

variable (q : Query)

def partition := q.v.D.orbits q.φ q.t q.ht

def kernel := q.partition.kernel q.s

theorem generated : listGroup q.kernel = q.v.D.orbitKernel q.φ :=
  q.partition.kernel_eq q.s q.hs

theorem short : q.kernel.length ≤ q.v.n ^ 2 :=
  (q.partition.kernel_length q.s).trans (Nat.pow_le_pow_left q.v.size.le 2)

def outside := q.v.D.outside q.kernel q.t

theorem exact_kernel (h : q.outside = none) : q.partition.action.toPerm.ker = q.φ.ker := by
  have e := q.v.D.outside_none q.kernel q.t h
  rw [q.generated,q.ht] at e
  exact le_antisymm e (q.v.D.ker_le_orbitKernel q.φ)

theorem strict (h : ¬q.outside = none) : ¬q.v.D.orbitKernel q.φ ≤ q.φ.ker := by
  obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp h
  have e := q.v.D.outside_some q.kernel q.t hg
  rw [q.generated,q.ht] at e
  exact fun hl => e.2 (hl e.1)

abbrev point : q.v.X := q.v.D.first

abbrev subgroup := q.v.D.fixedKernel q.φ q.point

theorem subgroup_eq : listGroup (q.v.D.fix q.point q.kernel) = q.subgroup := by
  rw [q.v.D.fix_eq,q.generated]

abbrev upper := fullList q.subgroup (q.v.D.fix q.point q.kernel) q.subgroup_eq
abbrev lower := q.v.D.denominator q.φ q.point q.t q.ht
abbrev domain := q.v.D.puncturedKernel q.φ q.point

theorem drop : Fintype.card {y // y ≠ q.point} < Fintype.card q.v.X :=
  Fintype.card_subtype_lt (not_not.mpr rfl)

def child (h : ¬q.outside = none) : Query where
  v := View.ofDomain q.domain
  s := q.upper
  hs := fullList_eq _ _ _
  T := q.T
  φ := q.φ.comp q.subgroup.subtype
  proper := q.v.D.fixedKernel_ne q.φ (q.strict h) q.point
  subnormal := q.v.D.fixedKernel_subnormal q.φ q.subnormal q.point
  t := q.lower
  ht := q.v.D.denominator_eq q.φ q.point q.t q.ht
  fuel := q.fuel - 1
  enough := by
    change Fintype.card {y // y ≠ q.point} < q.fuel - 1
    have h₁ := q.drop
    have h₂ := q.enough
    omega

theorem child_size (h : ¬q.outside = none) :
    (q.child h).v.n < q.v.n ∧
    (q.child h).s.length ≤ q.v.n ^ 2 ∧ (q.child h).t.length ≤ q.v.n ^ 2 := by
  refine ⟨q.drop.trans_le q.v.size.le,?_,?_⟩
  · change q.upper.length ≤ _
    rw [upper,fullList,liftList_length]
    exact (q.v.D.reduce_bound _).trans (Nat.pow_le_pow_left q.v.size.le 2)
  exact (q.v.D.denominator_length q.φ q.point q.t q.ht).trans
    (Nat.pow_le_pow_left q.v.size.le 2)

end GI.RAM.First.Atom.General.Query
