module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Selection
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Product

@[expose] public section

/-!
# Descending a proper cut

The selected nonzero row is lifted by the ordered product of
the powers read from the coordinate row. Normal closure above
the unchanged denominator gives the next upper generator list.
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

omit h in
theorem read_coordinate (z : ∀ i, (e i).V)
    (hz : Word Γ (fun i => Elimination.row (e i).coordinates.tests (z i)))
    (j : ∀ i, Fin (e i).handles.length) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((e i).coordinate (z i) (j i).val).val) := by
  let k := fun i => (j i).cast ((e i).suffix.size _ (e i).spans).2.symm
  have hi : Num Γ (fun i => (k i).val) := hj
  have hq := Elimination.value_at hz (j := k) hi
  exact Num.congr hq (fun i => congrArg ZMod.val (probe_eq (e i) (j i) (z i)))

theorem lift (z : ∀ i, (e i).V)
    (hz : Word Γ (fun i => Elimination.row (e i).coordinates.tests (z i))) :
    Scan.Table Γ (fun i => u i ((e i).lift (z i)).val) := by
  let n := fun i => (e i).handles.length
  have hn := h.liftFin n
  have hj := Num.finIndex Γ n
  have hc := read_coordinate (M := fun y => M y.1) (B := fun y => B y.1)
    (e := fun y => e y.1) (Γ := Γ.bindFin n) (fun y => z y.1) (hz.liftFin n) Sigma.snd hj
  have hx := hn.handle Sigma.snd hj
  let f := fun i (j : Fin (n i)) =>
    u i ((e i).handles.get j).val ^ ((e i).coordinate (z i) j.val).val
  apply Word.congr (folded f h.degree h.count (hx.power hn.degree hc))
  intro i
  exact congrArg (Codec.permutation _).put
    (product_eq (e i) (u i) (e i).handles (z i)).symm

theorem descend (C : ∀ i, (e i).frame.Cut)
    (hr : Word Γ (fun i => Elimination.rows (e i).coordinates.tests (C i).rows)) :
    PermList Γ (fun i => ((e i).descend (C i)).val.upper.gens.map (u i)) := by
  let z := fun i => ((e i).point (C i)).val
  exact h.toBase.grow (fun i => ((e i).lift (z i)).val) (h.lift z (h.point C hr))

end Interval
end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

