module

public import Isomorphism.LogSquared.CoordinateRAM.FirstOfFn
public import GIReduce.LogSquared.Coordinates.PairPick

@[expose] public section

/-! # Read the chosen pair from the actual perfect-cover permutation table -/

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

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    {m : α → ℕ} {u : ∀ i, G i →* Perm (m i)} {s : ∀ i, List (G i)}
    (inj : ∀ i, Function.Injective (u i))
variable [∀ i, Finite (G i)]
    (hm : Num Γ m) (hc : Num Γ (fun i => Nat.card (G i)))
    (hs : PermList Γ (fun i => (s i).map (u i)))
    {k : α → ℕ} (hk : Num Γ k)

include inj hm hc hs hk

theorem pairWords (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => u i (g i)))
    (he : ∀ i, ((s i).product (s i)).find? (test (s i) (k i) (g i)) =
      some (pick (s i) (k i) (g i))) :
    Scan.Table Γ (fun i => u i (pick (s i) (k i) (g i)).1) ∧
      Scan.Table Γ (fun i => u i (pick (s i) (k i) (g i)).2) := by
  have hn : Num Γ (fun i => (s i).length) := hs.count.congr fun _ => List.length_map _
  let t := fun i => test (s i) (k i) (g i)
  have e (i) : (List.ofFn (pair (s i))).find? (t i) = some (pick (s i) (k i) (g i)) := by
    rw [GI.LogSquared.Coordinates.Native.Peel.square]
    exact he i
  suffices hj : ∃ j : ∀ i, Fin ((s i).length * (s i).length),
      Num Γ (fun i => (j i).val) ∧ ∀ i, pair (s i) (j i) = pick (s i) (k i) (g i) by
    obtain ⟨j,hj,eq⟩ := hj
    obtain ⟨hx,hy⟩ := TensorPlay.halves hn j hj
    simp only [← eq]
    exact ⟨TensorPlay.memberAt (s := s) (u := u) hm hs _ hx,
      TensorPlay.memberAt (s := s) (u := u) hm hs _ hy⟩
  refine firstOfFn (f := fun i => pair (s i)) (q := t) (hn.mul hn) ?_ e
  intro β Δ a v r hr
  obtain ⟨hx,hy⟩ := TensorPlay.halves (hn.weaken v) r hr
  have left := TensorPlay.memberAt (s := fun z => s (a z)) (u := fun z => u (a z))
    (hm.weaken v) (Word.weaken hs v) _ hx
  have right := TensorPlay.memberAt (s := fun z => s (a z)) (u := fun z => u (a z))
    (hm.weaken v) (Word.weaken hs v) _ hy
  exact predecessor (s := fun z => s (a z)) (fun z => inj (a z)) (hm.weaken v) (hc.weaken v)
    (Word.weaken hs v) (hk.weaken v) (g := fun z => g (a z))
    (x := fun z => (pair (s (a z)) (r z)).1) (y := fun z => (pair (s (a z)) (r z)).2)
    (Word.weaken hg v) left right

end CoverPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
