module

public import GIReduce.Position.Batches.Selection.Step

@[expose] public section

/-!
# Preparing the two conjugation actions from generators

Only the upper subgroup of the flag needs small index. Even a kernel of
factorial index requires at most the logarithm of the order many points
in its conjugacy orbit. All the equality tests below use sifting.
-/

namespace GI.Position.Batches.Selection

structure Supplied (G : Type*) [Group G] (cap : ℕ) extends Flag G where
  ks : List G
  vs : List G
  hk : listGroup ks = K
  hv : listGroup vs = V
  small : V.index ≤ cap

namespace Supplied

variable {H P : Type*} [Group H] [DecidableEq H] {J : Subgroup H} [J.Normal]
  [Fintype P] [DecidableEq P] (ρ : RightAction H P) (ps : List P)
  (hρ : Function.Injective ρ.toPerm) (hp : ∀ p, p ∈ ps)
  (s : List H) (hs : listGroup s = ⊤) (js : List J) (hj : listGroup js = ⊤)
  {cap : ℕ} (D : Supplied J cap)

def roster : List H :=
  let := Flag.decOrbit ρ ps hρ hp D.K D.ks D.hk
  D.toFlag.roster s (Fintype.card P * Fintype.card P)

include hs in
theorem roster_ready : D.toFlag.Roster (D.roster ρ ps hρ hp s) := by
  let : Finite H := Finite.of_injective _ hρ
  let := Flag.decOrbit ρ ps hρ hp D.K D.ks D.hk
  exact D.toFlag.ready s hs _ (by simpa only [Nat.card_eq_fintype_card (α := P)] using card_le_degree_pow ρ hρ)

theorem roster_length :
    (D.roster ρ ps hρ hp s).length ≤ Fintype.card P * Fintype.card P := by
  let : Finite H := Finite.of_injective _ hρ
  let := Flag.decOrbit ρ ps hρ hp D.K D.ks D.hk
  exact D.toFlag.length s _ (by simpa only [Nat.card_eq_fintype_card (α := P)] using card_le_degree_pow ρ hρ)

def labels : List J :=
  transversals js cap (ρ.comap J.subtype) ps (restricted_faithful _ _ hρ) hp D.vs

omit [J.Normal] in
include hj in
theorem labels_spec : (D.labels ρ ps hρ hp js).length ≤ cap ∧
    Covers D.V (D.labels ρ ps hρ hp js) := by
  have h := transversals_spec js cap (ρ.comap J.subtype) ps
    (restricted_faithful _ _ hρ) hp D.vs hj (by rw [D.hv]; exact D.small)
  rwa [D.hv] at h

def points : List (Flag.Orbit D.V) :=
  D.toFlag.points (D.roster ρ ps hρ hp s) (D.labels ρ ps hρ hp js)

include hj

theorem points_length :
    (D.points ρ ps hρ hp s js).length ≤ Fintype.card P * Fintype.card P * cap := by
  rw [points,Flag.points_length]
  exact Nat.mul_le_mul (D.roster_length ρ ps hρ hp s) (D.labels_spec ρ ps hρ hp js hj).1

include hs

theorem full : ∀ p, p ∈ D.points ρ ps hρ hp s js :=
  D.toFlag.points_full _ _ (D.roster_ready ρ ps hρ hp s hs) (D.labels_spec ρ ps hρ hp js hj).2

def assemble : Step H (Nat.card P * Nat.card P) :=
  let := Flag.decOrbit ρ ps hρ hp D.V D.vs D.hv
  let := Fintype.ofList _ (D.full ρ ps hρ hp s hs js hj)
  D.toFlag.step ρ ps (js.map J.subtype) hρ hp
    (by rw [listGroup_map,hj,Subgroup.map_top,Subgroup.subtype_range])
    _ (D.roster_ready ρ ps hρ hp s hs) s hs

end Supplied
end GI.Position.Batches.Selection
