module

public import GITheory.Table.Label.Pull
public import GIReduce.Table.Label.OrbitPrice

@[expose] public section

/-!
# Running a transitive table through a representation of its image

Transfer the clustered action to the group acting on the actual table.
The kernel condition and local order estimates follow from the transfer.
This works even if many group elements induce the same row permutation.
-/

namespace GI.Tables.Label.Representation

open GI.Faithful GI.Tables.Fixed

variable {G H P : Type} [Group G] [Group H] [Group P] {s d k c : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (τ : RightAction H (Fin k)) (i : Fin k)

def width (k d c : ℕ) := Nat.clog 2 ((Scales.mk d).P ^ c * k ^ c)

def policy (z : Representation P) (h : z.Bounded k d c) (π : H →* P) :
    Policy (z.layer.comap π) (width k d c) :=
  .listed (fun j => (z.layer.local_order π j).trans
    ((h.order j).trans (Nat.le_pow_clog (by decide) _)))

variable (z : Representation τ.toPerm.range) (h : z.Bounded k d c)

theorem kernel_le :
    (z.action.comap τ.toPerm.rangeRestrict).toPerm.ker ≤ τ.toPerm.ker :=
  (z.kernel _).le.trans τ.toPerm.ker_rangeRestrict.le

variable (a : Cells H k)

def solve : Cmd R r t (Answer H) :=
  Orbit.transitive S r t hd τ i z.positive (z.policy h τ.toPerm.rangeRestrict)
    (z.kernel_le τ) a

variable (f : Replies R r t)

theorem solve_exact (ht : ∀ j, ∃ g, τ.act i g = j) (hc : Compatible τ (entries a))
    (hv : Valid f (z.solve S r t hd τ i h a)) :
    Exact ((z.solve S r t hd τ i h a).run f) (Matches τ (entries a)) :=
  Orbit.transitive_exact S r t hd τ i _ _ _ a f ht hc hv

theorem solve_compact : Compact s ((z.solve S r t hd τ i h a).run f) :=
  Orbit.transitive_compact _ _ _ _ _ _ _ _ _ _ _

end GI.Tables.Label.Representation
