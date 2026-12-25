module

public import GIReduce.Table.Label.CellPrice

@[expose] public section

/-!
# Paying for all target alternatives

For a transversal of length i, the sum of the retained volumes is at
most i² times the parent volume. This is the only multiplicative change
to the child charge. Even when one list is empty, setup and the costs
of the explicit tables fit the unit allowance for the current node.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d W : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G} {M K P Q : Subgroup H}
    (S : Scope R H) (h : Scale R r t W) (hd : 1 ≤ d) (f : Replies R r t)
    (e : Refinement M K P Q) (a : Scheme H P Q)
    [DecidableEq I] [DecidableEq J] [DecidableEq H]
    (child : Worker R r t H (I × H) (J × H))

include h in
theorem refineStep_priced (hp : e.lower.gens.length ≤ W) (hq : e.upper.gens.length ≤ W)
    (ha : Worker.Priced f child W a) :
    Worker.Priced f (refineStep S hd e child) W (.refine e a) := by
  intro L B c hl hb hc
  let := e.upper.member S
  rw [Scheme.expansion, ← Nat.mul_assoc, ← L.fragments_length] at hl
  rw [Scheme.expansion, ← Nat.mul_assoc, ← B.fragments_length] at hb
  have hs := (L.fragments e.reps).original_bound a hl
  have ht := (B.fragments e.reps).original_bound a hb
  have hu := refine_setup h e L B hp hq hs ht
  have h₀ := price_one W (L.volume_pos B)
  rw [refineStep, Scheme.nodes, price_add]
  cases he : (L.fragments e.reps).rows with
  | nil =>
    have hm := ((Size.up h.two hu (by decide : 19 ≤ 34)).trans h₀).trans (Nat.le_add_right _ (price W (e.reps.length ^ 2 * a.nodes) (L.volume B)))
    apply Charges.raise (x := refineUnits e L B s * t.measure R ^ r.operation + 0)
      (n := 0) _ (by rwa [Nat.add_zero]) (Nat.zero_le _) le_rfl
    exact Charges.charge _ (Charges.done _)
  | cons u us =>
    have hh : u ∈ (L.fragments e.reps).rows := by rw [he]; exact List.mem_cons_self
    let A := L.fragments e.reps
    let D := B.fragments e.reps
    let grid := tabulate A D (e.lower.cell S r t hd L B c)
    have hg : Small s (grid.run f) := tabulate_small A D _ f
      (fun i _ j _ => e.lower.cell_compact S r t hd L B c i j f)
    let call := fun v => child (A.fiber Q u) (D.fiber Q v) (grid.run f)
    let w := fun v => (A.fiber Q u).volume (D.fiber Q v)
    have hk := alternatives_weighted S (targets B Q e.reps) call f w
      (C := a.nodes * W ^ 34) (bits := W ^ 26) (fun v _ => ha _ _ _
        ((Nat.mul_le_mul_right _ (A.fiber_count Q u)).trans hl)
        ((Nat.mul_le_mul_right _ (D.fiber_count Q v)).trans hb) hg)
    have hx := price_mono W a.nodes (L.fragment_volume B Q e.reps hh)
    rw [price_mul] at hx
    have hy := Size.plus h.two (le_refl (W ^ 20)) (target_setup h e B ht)
    have hz := (Size.up h.two (Size.plus h.two hu hy) (by decide : 22 ≤ 34)).trans h₀
    have hn := (Nat.pow_le_pow_right h.one (by decide : 3 ≤ 34)).trans h₀
    have hm := Nat.add_le_add hz hx
    rw [Nat.add_assoc, Nat.add_assoc] at hm
    apply Charges.raise _ hm (Nat.add_le_add hn hx) le_rfl
    apply Charges.charge
    apply Charges.bind (refine_table S h hd f e L B hs ht c hc)
    exact hk

end GI.Tables.Label
