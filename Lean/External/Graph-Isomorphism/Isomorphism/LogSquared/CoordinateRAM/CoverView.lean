module

public import Isomorphism.LogSquared.CoordinateRAM.PairWords

@[expose] public section

/-! # Inputs for a uniform perfect-cover computation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic

variable {α : Type} {Γ : Formula.Context α}

namespace CoverPlay

open GI.LogSquared.Coordinates.Native.Peel
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine
open scoped commutatorElement

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)] [∀ i, Finite (G i)]
    [∀ i, Group.IsPerfect (G i)] {m : α → ℕ} {u : ∀ i, G i →* Perm (m i)}
    {s : ∀ i, List (G i)} {g : ∀ i, G i}
structure Listed (Γ : Formula.Context α) (u : ∀ i, G i →* Perm (m i))
    (s : ∀ i, List (G i)) : Prop where
  faithful : ∀ i, Function.Injective (u i)
  degree : Num Γ m
  order : Num Γ (fun i => Nat.card (G i))
  rows : PermList Γ (fun i => (s i).map (u i))
  full : ∀ i x, x ∈ s i

variable (d : Listed Γ u s)

include d
omit [∀ i, DecidableEq (G i)] [∀ i, Finite (G i)] [∀ i, Group.IsPerfect (G i)] in
theorem Listed.pull {β : Type} {Δ : Formula.Context β} {e : β → α} (v : Inclusion Γ Δ e) :
    Listed Δ (fun i => u (e i)) (fun i => s (e i)) :=
  ⟨fun i => d.faithful (e i),d.degree.weaken v,d.order.weaken v,Word.weaken d.rows v,
    fun i => d.full (e i)⟩

def digits (s : ∀ i, List (G i)) (g : ∀ i, G i) (k : α → ℕ) (i : α) :=
  pick (s i) (Nat.card (G i) - k i - 1) (rest (s i) (g i) (k i))

theorem Listed.digitsAt (k : α → ℕ) (hk : Num Γ k)
    (hr : Scan.Table Γ (fun i => u i (rest (s i) (g i) (k i)))) :
    Scan.Table Γ (fun i => u i (digits s g k i).1) ∧
      Scan.Table Γ (fun i => u i (digits s g k i).2) :=
  pairWords d.faithful d.degree d.order d.rows ((d.order.sub hk).sub (Num.const Γ 1))
    (fun i => rest (s i) (g i) (k i)) hr (fun i => pairAt (s i) (d.full i) (g i) (k i))

end CoverPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
