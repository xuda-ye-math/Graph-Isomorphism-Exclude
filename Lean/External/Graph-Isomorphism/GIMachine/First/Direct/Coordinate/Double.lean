module

public import GIMachine.First.Direct.Coordinate.Action

@[expose] public section

/-!
# Two copies of the local action

On each extension generator the first and second projections act
on separate copies of the point set. The parent of a duplicated
point keeps its outer copy number.
-/

namespace GI.RAM.First.Direct.Coordinate

open Formula GI.Tables GI.Tables.Fixed.Joint GI.Tables.Label.Columns

section Geometry

variable {H : Type} [Group H] {d s : ℕ} {x : Section d s H} (z : Column x)

theorem both_apply (g : x.pairs) (y : Fin (2*z.n)) :
    z.labels.points.toPerm g y =
      tag (column y) (if (column y).val = 0 then z.points.toPerm g.val.1 (point y)
        else z.points.toPerm g.val.2 (point y)) := by
  change tag (column y) (z.points.act (point y) (Column.projection x (column y) g⁻¹)) = _
  rw [map_inv]
  split
  · next h =>
    rw [show column y = (0 : Fin 2) from Fin.ext h,Column.first]
    rfl
  · next h =>
    rw [show column y = (1 : Fin 2) from Fin.ext (by omega),Column.second]
    rfl

end Geometry

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {H : α → Type}
    [∀ i, Group (H i)] {u : ∀ i, Section (d i) (s i) (H i)}
    (z : ∀ i, Column (u i))

theorem both (hn : Num Γ (fun i => (z i).n)) (g : ∀ i, (u i).pairs)
    (left : Scan.Table Γ (fun i => (z i).points.toPerm (g i).val.1))
    (right : Scan.Table Γ (fun i => (z i).points.toPerm (g i).val.2)) :
    Scan.Table Γ (fun i => (z i).labels.points.toPerm (g i)) := by
  let n := fun i => 2*(z i).n
  let D := Γ.bindFin n
  let j := fun t : Σ i, Fin (n i) => point t.2
  obtain ⟨hc,hp⟩ := coordinates (n := fun _ => 2) Sigma.snd (hn.liftFin n) (Num.finIndex Γ n)
  have a := (left.liftFin n).apply (j := j) hp
  have b := (right.liftFin n).apply (j := j) hp
  apply Scan.table ((Num.const Γ 2).mul hn)
  apply ((hc.iteEq (Num.const D 0) a b).add ((hn.liftFin n).mul hc)).congr
  intro t
  refine Eq.trans ?_ (congrArg Fin.val (both_apply (z t.1) (g t.1) t.2)).symm
  split <;> rfl

theorem both_parents {b : α → ℕ} (hn : Num Γ (fun i => (z i).n))
    (hm : Num Γ (fun i => (z i).m)) (hb : Num Γ b)
    (hp : ∀ i (y : Fin (z i).n), ((z i).layer.parent y).val = y.val / b i) :
    Word Γ (fun i => (Codec.nat.vector (z i).labels.n).put
      (fun y => ((z i).labels.layer.parent y).val)) := by
  let n := fun i => 2*(z i).n
  obtain ⟨hc,hy⟩ := coordinates (n := fun _ => 2) Sigma.snd (hn.liftFin n) (Num.finIndex Γ n)
  apply Word.vector ((Num.const Γ 2).mul hn)
  apply ((Atom.Prime.divide hy (hb.liftFin n)).add ((hm.liftFin n).mul hc)).congr
  intro t
  exact congrArg (fun j => j + (z t.1).m * (column t.2).val) (hp t.1 (point t.2)).symm

end GI.RAM.First.Direct.Coordinate
