module

public import GIReduce.Abelian.Types.NumberSites
public import GITheory.Abelian.Types.PullCriterion

@[expose] public section

/-!
# Numbered charts for the preliminary intersection

The kernel condition is independent of the enumeration used to compute
linear sums. The chart built here uses a fresh copy of each supporting
local domain, with the same numbering of the available top.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

structure Chart (p : Projection H Q) (ρ : LinearRight F G V) [Finite V] where
  width : ℕ
  map : p.synchronized ρ →* Equiv.Perm (Fin width)
  kernel : ∀ [Fintype (Index ρ H)], map.ker ≤ (p.denote ρ).ker

end GI.Abelian.Types.Projection

namespace GI.Abelian.Types.Layer

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V M I X : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
    {ρ : LinearRight F G V} {σ : LinearRight F G M} {H : Subgroup G}
    (L : Layer σ ρ H I)

namespace LocalPoints

variable {L} (D : L.LocalPoints X) [Finite V]

namespace Scan

variable {D} (r : D.Scan) [DecidableEq X] [DecidableEq (Index ρ H)]
    (labels : List (Index ρ H)) (hn : labels.Nodup) (hf : ∀ i, i ∈ labels)

variable {Q : Type*} [Group Q] [H.Normal] [Finite I]
    (p : Projection H Q) (hs : Semisimple ρ H)
    {m : ℕ} (u : Q →* Equiv.Perm (Fin m)) (hu : Function.Injective u)

def chart : p.Chart ρ where
  width := m + (r.carriers labels).length
  map := r.presentation labels hn hf p hs u
  kernel := by
    intro _
    rw [r.ker_presentation]
    exact D.kills_denotation p hs u hu

theorem chart_width :
    (r.chart labels hn hf p hs u hu).width = m + Nat.card D.Carrier :=
  congrArg (m + ·) (r.total_length labels hn hf)

omit [Finite I] [H.Normal] [DecidableEq X] [DecidableEq (Index ρ H)] in
theorem candidate_width :
    (r.carriers labels).length ≤ labels.length * r.points.length := by
  induction labels with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    erw [carriers,List.flatMap_cons,List.length_append,List.length_map,
      List.length_cons,Nat.succ_mul,add_comm (s.length * _)]
    exact Nat.add_le_add (by erw [site,List.length_map,List.length_attach]
                             exact List.length_filter_le _ _) ih

end Scan

end LocalPoints

end GI.Abelian.Types.Layer
