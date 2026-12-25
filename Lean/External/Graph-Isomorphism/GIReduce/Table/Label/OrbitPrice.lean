module

public import GIReduce.Table.Label.Orbit

@[expose] public section

/-!
# Uniform price of a transitive row orbit

The estimate uses only an upper bound on the number of rows, so the
same price applies to every computed orbit. The point domain and the
original group presentation remain fixed.
-/

namespace GI.Tables.Label.Orbit

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] [Group H] {s d n m u k W : ℕ}
    {R : Numbered d s G} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {p : Layer ρ σ} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (τ : RightAction H (Fin k)) (i : Fin k)
    (hn : 1 ≤ n) (mode : Policy p u) (hk : ρ.toPerm.ker ≤ τ.toPerm.ker)

def basis (n k : ℕ) :=
  16 + t.measure R + t.measure R ^ r.operation + s ^ 2 + n + S.gens.length +
    s ^ 2 + s ^ 2 + k + k

theorem basis_mono {l : ℕ} (h : k ≤ l) : basis S r t n k ≤ basis S r t n l := by
  unfold basis
  omega

theorem basis_lower (n k m u : ℕ) : basis S r t n k ≤ basis S r t n k * allowance m u :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))

theorem scale_bound :
    (problem S τ i hk).scale S r t (rows S τ i) (rows S τ i) m u ≤
      basis S r t n k * allowance m u := by
  apply Nat.mul_le_mul_right
  have hs : (problem S τ i hk).actors.gens.length ≤ s ^ 2 := stabilizer_length S τ i
  have ht : (problem S τ i hk).common.gens.length ≤ s ^ 2 := S.length
  have hr : (rows S τ i).rows.length = k := List.length_finRange
  unfold Input.baseSize basis
  rw [hr]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left hs _) ht) _) _

variable (hw : basis S r t n k * allowance m u ≤ W)

include hw in
theorem valid_scale : Scale R r t W := by
  have hb := (basis_lower S r t n k m u).trans hw
  constructor <;> apply le_trans _ hb <;> unfold basis <;> omega

include hw in
theorem count : k ≤ W := by
  apply le_trans _ ((basis_lower S r t n k m u).trans hw)
  unfold basis
  omega

include hw in
theorem transitive_within (c : Cells H k) (f : Replies R r t) (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (transitive S r t hd τ i hn mode hk c)
      ⟨W ^ 43, W ^ 41, W ^ 26⟩ := by
  have h := valid_scale S r t hw
  have hr := Nat.pow_le_pow_left (Size.add h.two (Size.one (count S r t hw)) (Size.one h.one)) 2
  rw [← Nat.pow_mul] at hr
  have hu := Size.mul (Size.mul hr h.gens) (Size.one h.operation)
  have hl := (scale_bound S r t τ i hk).trans hw
  have he := (problem S τ i hk).solve_within S r t (rows S τ i) (rows S τ i) mode
    (active hn) hd c f hc
  apply Charges.raise _ (Size.plus h.two hu (Nat.pow_le_pow_left hl 42))
    (Nat.pow_le_pow_left hl 41) (Nat.pow_le_pow_left hl 26)
  exact Charges.charge _ he

end GI.Tables.Label.Orbit
