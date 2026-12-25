module

public import GIReduce.Vector.Homogeneous.Enumeration.UpperBounds
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Abelian.Price

@[expose] public section

/-!
# A common upper bound for orbit and interval matching

The scale covers the padded basis and the area of the doubled label
tree. Repeating an orbit once for each of its points is covered by the
same charge used at the bottom of the lifted solvable interval.
-/

namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical

variable {G H : Type} [Group G] [Group H] {d k l s n a W : ℕ}
    {x : ImageTask d l} {R : Numbered k s G}
    (D : Projection k s x.b H x.P) (S : Scope R H) (r : Rates) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (aut : GI.Simple.ExceptionalAut.{0} d a) (z : Done x a)
    (f : Replies R r t) (hsmall : k ≤ d + s) (hN : x.N ≤ t.measure R)
    (hg : S.gens.length ≤ s ^ 2)
    (hW : (Prefix.majorant r a).eval (Scales.mk d).P (t.measure R) ≤ W)
    (hsize : t.measure R ≤ W) (hop : t.measure R ^ r.operation ≤ W)

include hsmall hN hg hW hsize hop

set_option exponentiation.threshold 1024 in
theorem orbit_metered (τ : RightAction H (Fin n))
    (hb : z.base.group.comap D.project ≤ τ.toPerm.ker) (i : Fin n)
    (c : Cells H n) (hn : n ≤ t.measure R ^ 4) (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (orbit D S r t hd hk aut z τ hb i c)
      (bill (W ^ 24) ((W ^ 24) ^ 20)) := by
  have scale : Label.Scale R r t W := ⟨hsize,hop⟩
  have he := (restriction D hd hk aut z τ hb i).solve_within S r t (by omega) c f
    (labels D S hd z τ hb i hN hW hsmall scale hg hn) hc
  rw [← pow_mul,← pow_mul,← pow_mul] at he
  rw [bill,← pow_mul,← pow_mul]
  apply Charges.raise (Charges.charge _ he)
  · exact Size.up scale.two (Size.plus scale.two (Nat.pow_le_pow_left hW 40) le_rfl)
      (by decide)
  · exact Size.up scale.two le_rfl (by decide)
  exact Size.up scale.two le_rfl (by decide)

open OrbitSolver in
theorem upper_metered : Metered t f (W ^ 24) 0 1 (upper D S r t hd hk aut z) := by
  intro n ρ hρ c hpos hn hc
  let V := W ^ 24
  let A : OrbitSolver R r t (z.base.group.comap D.project) := orbit D S r t hd hk aut z
  let call := one S t A ρ hρ c
  let l := List.ofFn ((fill S t A ρ hρ c).run f)
  have hs : ∀ y ∈ l, Compact s y := by
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    rw [at_index]
    dsimp only [one,A,orbit,Query.run]
    exact Label.Restriction.solve_compact S r t _ _ _ f
  have he : l.length = n := List.length_ofFn
  have hi := S.impose_within r t (show 1 ≤ k by omega) l f hs
  rw [he] at hi
  have hV := Nat.le_self_pow (by decide : 24 ≠ 0) W
  have sc : Label.Scale R r t V := ⟨hsize.trans hV,hop.trans hV⟩
  have hu := Collect.within none call f (List.finRange n)
    (size := fun q => q.val.measure R) (b := bill V (V ^ 20)) (fun i _ =>
      orbit_metered D S r t hd hk aut z f hsmall hN hg hW hsize hop _ _ _ _
        ((count S ρ i).trans hn) (fun _ _ => hc _ _))
  rw [List.length_finRange] at hu
  have hv := Charges.bind (k := fun a => S.impose r t (show 1 ≤ k by omega) (List.ofFn a)) hu
    (Charges.raise hi le_rfl le_rfl (Nat.pow_le_pow_left sc.packet 13))
  have hr := Abelian.rows sc hn
  have ho := Size.one sc.operation
  have hp := Size.plus sc.two hr (Size.one sc.one)
  have hq := Size.plus sc.two hr (Size.one sc.two)
  have hz := Size.plus sc.two (Size.mul (Size.mul hq sc.gens) ho)
    (Size.mul hq (sc.fee 15))
  have hf := Size.mul hr (le_refl (V ^ 20))
  have hsqr := Nat.pow_le_pow_left hp 2
  rw [← pow_mul] at hsqr
  have hw := Size.mul (Size.mul (Size.mul hr hsqr) sc.gens) ho
  have hw' := Size.plus sc.two hw (Size.plus sc.two hf hz)
  have hc' := Size.plus sc.two hf hp
  exact Charges.raise (Charges.charge _ hv)
    ((Size.up sc.two hw' (by decide)).trans (charge_start hpos))
    ((Size.up sc.two hc' (by decide)).trans (charge_start hpos)) le_rfl

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
