module

public import GIMachine.First.Affine.Single.Letters.Layer
public import GIMachine.First.Affine.Single.Letters.Sign
public import GIMachine.First.Affine.Single.Interface
public import GIMachine.First.Affine.Chart.Install

@[expose] public section

/-!
# Computing the orientation pairs of a correcting column

The natural table and the orientation table both use the same
element of the first factor's normalizer. Only the latter table
requires counting inversions. Its active set is the whole domain.
-/

namespace GI.RAM.First.Affine.Single.Letters

open Formula GI.Tables GI.Tables.Label.Columns

variable {α : Type} {Γ : Context α} {a : ℕ}
    {aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a}
    (C : Chart.LetterComputer aut)
    (z : α → Chart.Job) (hz : Chart.Seeded Γ z) (hs : ∀ i, ¬ (z i).Small a)
    (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val))

include C hz hg

theorem signed_value (u : ∀ i, Fin ((z i).w.reps.length * 2))
    (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => ((orientation (z i) aut (hs i)).points.act (u i) (g i)).val) := by
  let j := fun i => Label.Columns.column (u i)
  obtain ⟨hj,hy⟩ := Chart.coordinates u (Num.const Γ 2) hu
  obtain ⟨hd,hr⟩ := Chart.route Chart.orbit z hz g hg j hj
  have hp := C.action z hz hs (fun i => (z i).normalizer (j i) (g i)) hr
    (fun i => (z i).fixed (j i) (g i))
  have hsign := orientation_num (C.size z hz hs) hp (j := fun i => point (u i)) hy
  apply (Chart.tagged (Num.const Γ 2) (fun i => (z i).destination (j i) (g i)) hd _
    hsign).congr
  intro i
  exact congrArg Fin.val ((signed (z i) aut (hs i) (j i) (point (u i)) (g i)).symm.trans
    (congrArg (fun t => (orientation (z i) aut (hs i)).points.act t (g i)) (tag_point _)))

theorem signed_table :
    Scan.Table Γ (fun i => (orientation (z i) aut (hs i)).points.toPerm (g i)) := by
  let n := fun i => (z i).w.reps.length * 2
  have hn : Num Γ n := (Chart.count Chart.orbit z hz).mul (Num.const Γ 2)
  have hi := hg.inv hz.data.size
  have hv := signed_value C (fun j : Σ i, Fin (n i) => z j.1) (hz.liftFin n)
    (fun j => hs j.1) (fun j => (g j.1)⁻¹) (hi.liftFin n) Sigma.snd (Num.finIndex Γ n)
  exact Scan.table hn hv

theorem signed_marked : Marked Γ (fun i => orientation (z i) aut (hs i)) g := by
  let n := fun i => (z i).w.reps.length * 2
  have hm := Chart.count Chart.orbit z hz
  have hn : Num Γ n := hm.mul (Num.const Γ 2)
  have hf := signed_table C z hz hs g hg
  have hj := Num.finIndex Γ n
  refine ⟨hn,hm,?_,?_,?_⟩
  · exact (Chart.coordinates (Γ := Γ.bindFin n)
      (m := fun j => (z j.1).w.reps.length) (n := fun _ => 2)
      Sigma.snd (Num.const _ 2) hj).1
  · exact (Num.const _ 1).congr (fun j => (Image.bit_true (Finset.mem_univ j.2)).symm)
  · exact (hf.liftFin n).apply (j := Sigma.snd) hj

theorem natural_marked {n : α → ℕ} (τ : ∀ i, RightAction (z i).x.P (Fin (n i)))
    (hb : ∀ i, (z i).B.group ≤ (τ i).toPerm.ker) (p : ∀ i, Fin (n i))
    (ha : Num (Γ.bindFin fun i => (natural (z i) aut (hs i) (τ i) (hb i) (p i)).n)
      (fun j => Image.bit (j.2 ∈ (natural (z j.1) aut (hs j.1) (τ j.1) (hb j.1) (p j.1)).active))) :
    Marked Γ (fun i => natural (z i) aut (hs i) (τ i) (hb i) (p i)) g := by
  let m := fun i => (z i).w.reps.length * (z i).size aut (hs i)
  have hc := Chart.count Chart.orbit z hz
  have hv := C.size z hz hs
  have hm : Num Γ m := hc.mul hv
  have hf := Chart.large_table z Chart.orbit hz g hg C hs
  have hj := Num.finIndex Γ m
  refine ⟨hm,hc,?_,ha,?_⟩
  · exact (Chart.coordinates (Γ := Γ.bindFin m)
      (m := fun j => (z j.1).w.reps.length) (n := fun j => (z j.1).size aut (hs j.1))
      Sigma.snd (hv.liftFin m) hj).1
  · exact (hf.liftFin m).apply (j := Sigma.snd) hj

end GI.RAM.First.Affine.Single.Letters
