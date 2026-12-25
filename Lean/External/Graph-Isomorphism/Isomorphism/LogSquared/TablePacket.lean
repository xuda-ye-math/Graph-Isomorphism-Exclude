module

public import Isomorphism.LogSquared.TableRate

@[expose] public section

/-!
# Size of a numbered table with compressed cells

Only the rows can have a large polynomial exponent. This estimate
also covers a zero-degree cover and an empty row set.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Matching
open GI.Faithful GI.Tables GI.Bound GI.Vector.Homogeneous.Terminal
variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates} {t : Tables.Input G}
    (H : Hint d R μ)

def packetPower (u : ℕ) := (u+1)*14

theorem packet {u N : ℕ} (hl : 16 ≤ N) (hs : s ≤ N) (hg : R.gens.length ≤ N)
    (hr : t.rows ≤ (N+2)^u)
    (hc : ∀ i j z, t.cell i j = some z → z.generators.length ≤ (s+1)^2) :
    t.measure R ≤ (N+2)^packetPower u := by
  let a := (N+2)^(u+1)
  have ha : N+2 ≤ a := Nat.le_self_pow (Nat.succ_ne_zero u) _
  have hb : s+1 ≤ a := (by omega : s+1 ≤ N+2).trans ha
  have ht : t.rows+1 ≤ a := by
    have h : 1 ≤ (N+2)^u := Nat.one_le_pow _ _ (by omega)
    exact (by omega : t.rows+1 ≤ (N+2)^u*2).trans
      ((Nat.mul_le_mul_left _ (by omega : 2 ≤ N+2)).trans_eq (pow_succ _ _).symm)
  rw [packetPower,pow_mul]
  apply Tables.Size.packet _ (hl.trans ((Nat.le_add_right _ _).trans ha)) hb ht
  · simp only [Tables.Input.packet,List.length_map]
    exact hg.trans ((Nat.le_add_right _ _).trans ha)
  intro i j z h
  change (t.cell i j).map (GeneratorCoset.project R.action) = some z at h
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
  change (y.generators.map R.action).length ≤ _
  rw [List.length_map]
  exact ((hc i j y hy).trans (Nat.pow_le_pow_left hb _)).trans
    (Nat.pow_le_pow_right (by omega : 1 ≤ a) (by decide))

end GI.LogSquared.Matching
end
