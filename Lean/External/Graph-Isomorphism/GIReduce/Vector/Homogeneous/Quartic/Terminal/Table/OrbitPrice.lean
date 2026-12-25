module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Orbits

@[expose] public section

/-!
# Uniform cost on the original table record

The bound holds on arbitrary answer traces. Polynomial dependence on the
presentation is independent of its artificial composition-factor label.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G L : Type} [Group G] [Group L] {d k s e b : ℕ}
    {μ : G →* L} {r : Rates} (M : Service d r e b)
    (R : Numbered k s G) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (hg : GammaHat d L) (hv : Visible μ t)

variable (f : Replies R r t) (hsmall : k ≤ d + s)

include hsmall in
theorem orbit_cost :
    let w := W r d e b (t.measure R)
    Orbit.Priced (orbitCalls M R t hd hk hg hv) f ⟨w ^ 24,w ^ 5,w ^ 13⟩ := by
  let w := W r d e b (t.measure R)
  have h := scale R t r d e b
  have ht := t.header R
  dsimp only
  intro i
  let n := (t.orbit R i).rows
  let T := t.hierarchy R i
  have hn : n ≤ t.rows := Forest.orbit_le R t i
  have hn' : n ≤ w := (show n ≤ t.measure R by omega).trans h.packet
  have hT := T.visits_le.trans (Nat.pow_le_pow_left hn' _)
  have he := Size.mul (Size.mul (Nat.pow_le_pow_left hn' 2)
    (Size.add h.two (Size.one h.packet) (Size.one h.one))) (Size.one h.operation)
  have hu := Size.add h.two (Size.up h.two he (by decide : 2 + (1 + 1) + 1 ≤ 23))
    (Size.mul hT (le_refl (w ^ 20)))
  have hi := hierarchy_cost M R t hd hk hg hn (orbit_fixed R t hv i) _ T f hsmall
    (Tree.compress_small R (t.orbit R i).cell)
  exact Charges.raise (Charges.charge _ hi) hu (Size.mul hT (le_refl (w ^ 2))) le_rfl

def outer (r : Rates) (e b : ℕ) := exponent r e b * 29

include hsmall in
theorem program_cost :
    let z := amount d (outer r e b) (t.measure R)
    Query.Within (fun q => q.val.measure R) f (program M R t hd hk hg hv) ⟨z,z,z⟩ := by
  let w := W r d e b (t.measure R)
  let N := t.measure R
  have h := scale R t r d e b
  have ht := t.header R
  have hn : t.rows ≤ w := (show t.rows ≤ t.measure R by omega).trans h.packet
  have he := Size.plus h.two (h.fee 16) (Size.plus h.two (le_refl (w ^ 24)) (h.fee 15))
  have hz := Size.plus h.two (Size.mul (Size.one h.packet) (Size.one h.operation))
    (Size.mul (Size.one hn) he)
  have hb := Size.mul ((t.build_bound R).trans (Nat.pow_le_pow_left h.packet _))
    (Size.one h.operation)
  have hcost : t.buildUnits R * N ^ r.operation +
      (N * N ^ r.operation + t.rows * (N ^ (16 + r.operation) + (w ^ 24 + N ^ (15 + r.operation))))
        ≤ w ^ 29 := Size.plus h.two hb hz
  have hc : t.rows * (w ^ 5 + 1) ≤ w ^ 7 :=
    Size.mul (Size.one hn) (Size.plus h.two le_rfl (Size.one h.one))
  have hw := Orbit.within (by omega : 1 ≤ k) _ f (orbit_cost M R t hd hk hg hv f hsmall)
  dsimp only [outer,amount]
  rw [Nat.pow_mul]
  exact Charges.raise (Charges.charge _ hw) hcost (Size.up h.two hc (by decide))
    (Size.up h.two (max_le le_rfl (Nat.pow_le_pow_left h.packet _)) (by decide))

end GI.Vector.Homogeneous.Terminal.Row
