module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Coordinates

@[expose] public section

/-!
# Ordered multiplication of the powers used by a section lift

The quotient is abelian, whereas its preimage may be nonabelian.
The product below therefore keeps the exact order of liftAux.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief


open scoped IsMulCommutative GI.Vector.Affine.Frame.Chief.Elementary

section

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {B : M.NormalNode}
    (e : Elementary M B) (u : M.G →* Perm m)

theorem product_eq (l : List e.upper.group) (z : e.V) :
    u (e.liftAux l z).val = (List.ofFn fun j : Fin l.length =>
      u (l.get j).val ^ (e.suffix.read l j.val z).val).prod := by
  induction l generalizing z with
  | nil =>
    simp only [Elementary.liftAux,Subgroup.coe_one,map_one,List.length_nil,
      List.ofFn_zero,List.prod_nil]
  | cons x xs ih =>
    rw [List.ofFn_succ,List.prod_cons,Elementary.liftAux,Subgroup.coe_mul,Subgroup.coe_pow,
      map_mul,map_pow,ih]
    rfl

theorem probe_eq (j : Fin e.handles.length) (z : e.V) :
    e.coordinates.tests.get (j.cast (e.suffix.size _ e.spans).2.symm) z =
      e.coordinate z j.val := by
  simp only [Elementary.coordinates,GI.Faithful.Layer.Suffix.coords,List.get_eq_getElem,
    List.getElem_map,List.getElem_range]
  rfl

end

theorem folded {α : Type} {Γ : Context α} {n m : α → ℕ}
    (f : ∀ i, Fin (n i) → Perm (m i)) (hm : Num Γ m) (hn : Num Γ n)
    (hf : Scan.Table (Γ.bindFin n) (fun y => f y.1 y.2)) :
    Scan.Table Γ (fun i => (List.ofFn (f i)).prod) := by
  let l := fun i => List.ofFn (f i)
  let w := fun i k => (Codec.permutation (m i)).put (((l i).take k).prod)
  let Δ := (Γ.bindFin n).adjoin (fun y => w y.1 y.2.val)
  have step : Word Δ (fun y => w y.1 (y.2.val+1)) := by
    have hx : Scan.Table Δ (fun y => ((l y.1).take y.2.val).prod) := Word.input Δ none
    have hy : Scan.Table Δ (fun y => f y.1 y.2) := Word.pull hf id some (fun _ _ => rfl)
    have hd := (hm.liftFin n).pull (Δ := Δ) id some (fun _ _ => rfl)
    apply Word.congr (hx.mul hy hd)
    intro y
    have hlt : y.2.val < (l y.1).length := by
      unfold l
      rw [List.length_ofFn]
      exact y.2.isLt
    simp only [w,List.take_succ_eq_append_getElem hlt,List.prod_append,List.prod_singleton]
    simp only [l,List.getElem_ofFn]
  have init : Word Γ (fun i => w i 0) := Scan.Table.identity hm
  have b := hm.add (Num.const _ 1)
  apply (Word.iterateFin (v := w) init hn step (b.add (hm.mul b))
    (fun _ _ _ => Codec.permutation_length_le _)).congr
  intro i
  simp only [w,l,List.take_of_length_le (show (List.ofFn (f i)).length ≤ n i from
    List.length_ofFn.le)]

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

