module

public import GIReduce.LogSquared.Positions.TreePassivePanel

@[expose] public section

/-!
# Recursive input on the disjoint union of active and passive points
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree Discrepancy

open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

structure Instance (p : ℕ) [Fact p.Prime] (Y : Type) (z : Limits) where
  P : Panel z
  d : ℕ
  Output : Type
  q : Cyclic (ZMod p) (Full P.T Y) d Output

variable (v : Instance p Y z)

def Instance.domain : Domain v.q.H (Points v.P.T Y) where
  ρ := (onPoints v.P.T Y).comap v.q.incl
  faithful := by
    have eq (g : v.q.H) : ((onPoints v.P.T Y).comap v.q.incl).toPerm g =
        (onPoints v.P.T Y).toPerm (v.q.incl g) := by
      ext x
      rw [RightAction.toPerm_apply,RightAction.toPerm_apply,RightAction.comap_act,map_inv]
    intro g h he
    rw [eq,eq] at he
    exact v.q.injective (detects _ _ he)
  points := Finset.univ.toList
  covers := by simp
  nodup := Finset.nodup_toList _

def Panel.degree (P : Panel z) (Y : Type) [Fintype Y] :=
  (∑ i, Fintype.card (P.T i)) + Fintype.card Y

theorem Panel.degree_le (P : Panel z) (B : Finset P.I) (Y : Type) [Fintype Y] :
    (P.without B).degree Y ≤ P.degree Y := by
  change (∑ i, rest B (fun j => Fintype.card (P.T j)) i) + Fintype.card Y ≤ _
  rw [rest_sum]
  exact Nat.add_le_add (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) le_rfl

omit [DecidableEq Y] in
theorem Instance.generators : v.q.seeds.entries.length ≤ (v.P.degree Y)^2 := by
  have h := v.q.seeds.short.trans (card_le_degree_pow v.domain.ρ v.domain.faithful)
  rw [Nat.card_eq_fintype_card,points_count,← pow_two] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

structure Bases where
  e : ℕ
  m : ℕ
  n : ℕ
  field : Basis (Fin e) (ZMod p) v.q.F
  coeff : Basis (Fin m) v.q.F v.q.C
  space : Basis (Fin n) v.q.F v.q.V

omit [Fintype Y] [DecidableEq Y] in
theorem Bases.size (U : Bases v) : U.e * U.n = v.d := by
  have h := v.q.size
  rwa [finrank_eq_card_basis U.field,finrank_eq_card_basis U.space,
    Fintype.card_fin,Fintype.card_fin] at h

end Passive

end Mixed
end GI.LogSquared.Positions
end

