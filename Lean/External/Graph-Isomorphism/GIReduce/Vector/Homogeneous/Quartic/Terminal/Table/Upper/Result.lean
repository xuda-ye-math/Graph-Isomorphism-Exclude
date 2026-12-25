module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Upper.Solver
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Upper.Bounds
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Abelian.Scale

@[expose] public section

/-!
# Uniform price of the lifted upper solver

A sixth power of the image scale covers the basis and local allowance.
The twelfth power then covers the 26th power for query size in the
common 13th-power budget of the solvable series.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G H : Type} [Group G] [Group H] {d k l s W : ℕ}
    {x : ImageTask d l} {R : Numbered k s G}
    (D : Projection k s x.b H x.P) (S : Scope R H) (r : Rates) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (z : Radical.Done x (exponent d)) (f : Replies R r t)

theorem upper_metered (hsmall : k ≤ d + s) (hN : x.N ≤ t.measure R)
    (hg : S.gens.length ≤ s ^ 2)
    (hW : (Prefix.majorant r (exponent d)).eval (Scales.mk d).P (t.measure R) ≤ W)
    (hsize : t.measure R ≤ W) (hop : t.measure R ^ r.operation ≤ W) :
    Metered t f (W ^ 12) 0 1 (upper D S r t hd hk z) := by
  intro n τ hb c hpos hn hc
  have scale : Label.Scale R r t W := ⟨hsize,hop⟩
  have he := Label.Orbit.solve_within S r t (by omega) τ (Upper.positive hd z)
    (Upper.policy D hd z) ((Upper.kernel D hd z).le.trans hb) c f
    (Upper.labels hd z hN hW S hsmall scale hg hn) hc
  rw [← pow_mul,← pow_mul,← pow_mul] at he
  have hm : W ^ (12 * 34) ≤ charge (W ^ 12) n 0 1 := by
    rw [pow_mul]
    exact charge_start hpos
  apply Charges.raise (Charges.charge _ he)
  · exact (Size.up scale.two (Size.plus scale.two (Nat.pow_le_pow_left hW 20) le_rfl)
      (by decide)).trans hm
  · exact (Size.up scale.two le_rfl (by decide)).trans hm
  rw [← pow_mul]

end GI.Vector.Homogeneous.Terminal.Row
