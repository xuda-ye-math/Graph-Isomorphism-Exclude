module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightPanel

@[expose] public section

/-! # Handle short, long and mismatched pairs of light subsets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}

open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.LogSquared.Positions.Mixed (limit level)

open scoped _root_.Classical

def allowed (a : PointBoard) (r : ℕ) (k : Finset a.LightSite) :=
  k.card ≤ limit r (level a.u)

theorem small_pair (a : PointBoard) [Fintype a.I] {r : ℕ}
    (l : LinearLayout a.A a.w a.u r a.p) (c : a.Batches r) (k j : Finset a.LightSite)
    (hk : a.allowed r k) (hj : a.allowed r j) :
    a.paddedLight l c k j = c ⟨k,hk⟩ ⟨j,hj⟩ := by
  have step {G X : Type} [Group G] (s : List G) (P : X → Prop) [DecidablePred P]
      (b : Tables.Subset.Cells G (Subtype P)) (i j : X) (hi : P i) (hj : P j) :
      Tables.Subset.pad s P b i j = b ⟨i,hi⟩ ⟨j,hj⟩ := by
    simp only [Tables.Subset.pad,dite_eq_left hi,dite_eq_left hj]
  exact @step _ _ _ _ _ (fun _ => Nat.decLe _ _) c k j hk hj

theorem spare_pair (a : PointBoard) [Fintype a.I] {r : ℕ}
    (l : LinearLayout a.A a.w a.u r a.p) (c : a.Batches r) (k j : Finset a.LightSite)
    (h : ¬ (a.allowed r k ∧ a.allowed r j)) :
    a.paddedLight l c k j =
      if ¬a.allowed r k ∧ ¬a.allowed r j then Tables.Subset.whole (a.initialList l.slots)
      else none := by
  have step {G X : Type} [Group G] (s : List G) (P : X → Prop) [DecidablePred P]
      (b : Tables.Subset.Cells G (Subtype P)) (i j : X) (hn : ¬(P i ∧ P j)) :
      Tables.Subset.pad s P b i j = if ¬P i ∧ ¬P j then Tables.Subset.whole s else none := by
    by_cases hi : P i
    · simp [Tables.Subset.pad,hi,show ¬ P j from fun y => hn ⟨hi,y⟩]
    by_cases hj : P j <;> simp [Tables.Subset.pad,hi,hj]
  have ht := @step _ _ _ (a.initialList l.slots) (fun k : Finset a.LightSite =>
    k.card ≤ limit r (level a.u)) (fun _ => Nat.decLe _ _) c k j h
  refine ht.trans ?_
  unfold allowed
  split <;> rfl

variable {r : α → ℕ} {k : ∀ i, Finset (x i).LightSite}
abbrev LightMask (Γ : Formula.Context α) (x : α → PointBoard)
    (k : ∀ i, Finset (x i).LightSite) :=
  Cover.Shown Γ (fun i => (x i).lightDeck) k

theorem readLimit (q : Num Γ r) (u : Num Γ (fun i => (x i).u)) :
    Num Γ (fun i => limit (r i) (level (x i).u)) := by
  have l := (Num.const Γ 2).mul (Cap.log_num (u.add (Num.const Γ 2)))
  exact (Num.const Γ 3).mul (q.mul ((l.mul l).congr fun _ => (pow_two _).symm))

theorem readShort (p : Num Γ (fun i => limit (r i) (level (x i).u))) (m : LightMask Γ x k) :
    Num Γ (fun i => bit ((x i).allowed (r i) (k i))) :=
  (bit_isZero ((Cover.Shown.card m).sub p)).congr fun _ =>
    congrArg bit (propext Nat.sub_eq_zero_iff_le)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
