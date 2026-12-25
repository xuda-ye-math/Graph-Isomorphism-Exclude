module

public import GIMachine.First.Direct.Coordinate.Columns
public import GIMachine.First.Direct.Extension.Stabilizer
public import GIMachine.First.Direct.Row
public import GIMachine.First.Direct.Wide

@[expose] public section

/-!
# The two stabilizers of a transitive direct section

Even a stabilizer of the unique parent is computed by the specified
compression routine. Retaining its precise list order matters for
the second stabilizer and for every subsequent request.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Direct GI.Tables GI.Tables.Fixed.Joint
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {H : α → Type}
    [∀ i, Group (H i)] {u : ∀ i, Section (d i) (s i) (H i)}

theorem parentColumns (h : Given Γ u) :
    Image.PermList Γ (fun i => (u i).parentBase.gens.map (u i).parentBase.action) := by
  have count : Num Γ (fun i => (u i).orbits.count) :=
    (Num.const Γ 1).congr (fun i => (h.single i).symm)
  have place : Num Γ (fun i => (u i).a.val) := by
    apply (Num.const Γ 0).congr
    intro i
    have hi := Nat.lt_of_lt_of_le (u i).a.isLt (h.single i).le
    omega
  apply Extension.compressed (fun i => (u i).base) (fun i => (u i).orbits.action)
    (fun i => (u i).a) h.size count place
  apply Word.congr (Extension.withIdentity (fun i => (u i).base.gens)
    (fun i => (u i).base.action) h.size count (h.read _ h.ambient))
  intro i
  apply congrArg (Tables.Packet.columnCodec _ _).list.put
  apply List.map_congr_left
  intro g _
  refine Prod.ext rfl ?_
  apply Equiv.ext
  intro j
  exact (Extension.only (u i) (h.single i) _).trans
    (Extension.only (u i) (h.single i) _).symm

theorem renumber {n m : ℕ} (e : n = m) (p : Perm n) :
    (Codec.permutation m).put ((finCongr e).permCongr p) =
      (Codec.permutation n).put p := by
  subst m
  rfl

theorem childAction (h : Given Γ u) (g : ∀ i, (u i).acting)
    (hg : Scan.Table Γ (fun i => (u i).base.action (g i).val)) :
    Scan.Table Γ (fun i => (u i).action.toPerm (g i)) := by
  apply Word.congr (rowAction u h (fun i => (g i).val) hg)
  intro i
  let t := u i
  have eq := conjugate t.orbits.layer t.a (Extension.only t (h.single i)) (g i)
  change (Codec.permutation t.n).put (t.source.toPerm (g i).val) = _
  rw [← eq]
  exact renumber _ _

set_option maxHeartbeats 450000 in
theorem rowColumns (h : Given Γ u) :
    Image.PermList Γ (fun i => (u i).rowBase.gens.map (u i).rowBase.action) := by
  let l := fun i => (u i).parentBase.gens
  let k := fun i => (l i).length
  let t := fun i (g : (u i).acting) => (u i).parentBase.action g
  let g := fun z : Σ i, Fin (k i) => (l z.1).get z.2
  have v := parentColumns h
  have count := Atom.Probe.count (l := l) (f := t) v
  have data := Atom.Probe.entries (l := l) (f := t) v h.size
  have degree : Num Γ (fun i => (u i).degree) := by
    apply h.rows.congr
    intro i
    exact ((congrArg List.length (all_points (u i).orbits.layer (u i).a
      (Extension.only (u i) (h.single i)))).trans List.length_finRange).symm
  apply Extension.compressed (fun i => (u i).parentBase) (fun i => (u i).action)
    (fun i => (u i).origin) h.size degree (Num.const Γ 0)
  exact Extension.paired l t (fun i => (u i).action.toPerm) h.size degree v
    (Atom.Probe.mapTables (l := l) (fun i => (u i).action.toPerm) count
      (childAction (h.liftFin k) g data))

theorem extensionPairs {d s : ℕ} {H : Type} [Group H] (x : Section d s H) :
    x.extension.gens.map (fun g => (x.base.action g.val.1.val,x.base.action g.val.2.val)) =
      x.factor.upper.map (fun g => (x.base.action g,(1 : Perm s))) ++
      x.rowBase.gens.map (fun g => (x.rowBase.action g,x.rowBase.action g)) := by
  simp only [Section.extension,Fixed.Pair.generators,List.map_append,List.map_map]
  congr 1
  rw [Section.upperGens,inside,List.map_map,List.map_map]
  change x.factor.upper.attach.map (fun g => (x.base.action g.val,x.base.action 1)) = _
  simp only [map_one]
  have eq := List.attach_map_val (l := x.factor.upper)
    (f := fun g => (x.base.action g,(1 : Perm s)))
  exact eq

theorem extensionColumns (h : Given Γ u) :
    Scan.Batch Γ (fun i => (u i).extension.gens.map
      (fun g => ((u i).base.action g.val.1.val,(u i).base.action g.val.2.val))) := by
  have row := rowColumns h
  have shift := Extension.withIdentity (fun i => (u i).factor.upper)
    (fun i => (u i).base.action) h.size h.size (h.read _ h.upper)
  have diagonal := Extension.paired (fun i => (u i).rowBase.gens)
    (fun i => (u i).rowBase.action) (fun i => (u i).rowBase.action) h.size h.size row row
  exact Word.congr (Extension.append shift diagonal) fun i =>
    congrArg (Tables.Packet.columnCodec _ _).list.put (extensionPairs (u i)).symm

end GI.Quartic.TableRAM.Primitive

