module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Pivot

@[expose] public section

/-!
# Reading section vectors from arbitrary representatives

A prefix computation stores the image of one current remainder.
It yields the coordinates in handle order without enumerating
the quotient or constructing a group representation of it.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

open scoped IsMulCommutative GI.Vector.Affine.Frame.Chief.Elementary

variable {α β : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)}
    {B : ∀ i, (M i).NormalNode}
    {e : ∀ i, Elementary (M i) (B i)}

namespace Interval

variable (h : Interval (M := M) (B := B) Γ u e)
include h

variable (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))
    (z : ∀ i, (e i).V)
    (hz : ∀ i, QuotientGroup.mk' (B i).group (g i) = (z i).toMul.val)
include hz

theorem advance (j : ∀ i, Fin (e i).handles.length) (hj : Num Γ (fun i => (j i).val))
    (hr : Scan.Table Γ (fun i => u i ((e i).remainderLift (g i) (z i) (j i).val))) :
    Scan.Table Γ (fun i => u i ((e i).remainderLift (g i) (z i) ((j i).val+1))) := by
  have hc := h.pivot j hj g z hz hr
  have hx := h.handle j hj
  apply Word.congr (hr.mul ((hx.power h.degree hc).inv h.degree) h.degree)
  intro i
  dsimp only
  rw [(e i).remainderLift_step (g i) (z i) _ (j i).isLt,map_mul,map_inv,map_pow]
  rfl

include hg

theorem remainder {k : α → ℕ} (hk : Num Γ k) (hl : ∀ i, k i ≤ (e i).handles.length) :
    Scan.Table Γ (fun i => u i ((e i).remainderLift (g i) (z i) (k i))) := by
  let w := fun i t => (Codec.permutation (m i)).put (u i ((e i).remainderLift (g i) (z i) t))
  let Δ := (Γ.bindFin k).adjoin (fun y => w y.1 y.2.val)
  let j := fun y : Σ i, Fin (k i) => y.2.castLE (hl y.1)
  have step : Word Δ (fun y => w y.1 (y.2.val+1)) := by
    have ht := h.pull (Δ := Δ) Sigma.fst (some ∘ some) (fun _ _ => rfl)
    exact ht.advance (fun y => g y.1) (fun y => z y.1) (fun y => hz y.1)
      j ((Num.finIndex Γ k).pull id some (fun _ _ => rfl)) (Word.input Δ none)
  have b := h.degree.add (Num.const _ 1)
  exact Word.iterateFin (v := w) hg hk step (b.add (h.degree.mul b))
    (fun _ _ _ => Codec.permutation_length_le _)

theorem coordinate (j : ∀ i, Fin (e i).handles.length) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((e i).coordinate (z i) (j i).val).val) :=
  h.pivot j hj g z hz (h.remainder g hg z hz hj (fun i => (j i).isLt.le))

theorem row : Word Γ (fun i => Elimination.row (e i).coordinates.tests (z i)) := by
  let n := fun i => (e i).handles.length
  have hq := (h.liftFin n).coordinate (fun y => g y.1) (hg.liftFin n)
    (fun y => z y.1) (fun y => hz y.1) Sigma.snd (Num.finIndex Γ n)
  let f := fun i j => Codec.nat.put (((e i).coordinate (z i) j).val)
  have hw := Word.tabulateFin h.count (f := fun i j => f i j.val) hq.put
  apply (h.count.put.append hw).congr
  intro i
  rw [flatMap_range _ (f i)]
  change _ = Codec.nat.put ((e i).coordinates.tests.map fun c => (c (z i)).val).length ++
    ((e i).coordinates.tests.map fun c => (c (z i)).val).flatMap Codec.nat.put
  simp only [Elementary.coordinates,GI.Faithful.Layer.Suffix.coords,List.length_map,
    List.length_range,List.flatMap_map]
  rfl

end Interval
end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

