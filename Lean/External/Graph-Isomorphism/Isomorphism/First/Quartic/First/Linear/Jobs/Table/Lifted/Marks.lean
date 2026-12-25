module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.PadAction

@[expose] public section

/-!
# Marked actions with inert copy tags

The original action is recovered in the scope generator order. Each
new column uses the lifted parent permutation and fixes its own tag.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open Labelled.Subsets (Place Permit RunsAt)
open GI.Vector.Homogeneous.Terminal


namespace Point

variable (b : Point)

abbrev width := localWidth b.n (narrow b.y.d Row.Enumeration.familyExponent)
abbrev tags := Padding.tags b.z.k b.width
abbrev pulled := Pad.pull b.z.D.project b.M
abbrev marks := Pad.extended b.pulled b.y.d b.tags
abbrev limit :=
  ((areaCap Row.Enumeration.familyExponent).eval (Scales.mk b.y.d).P (b.y.x.N + b.n)) ^ 2

theorem area : Label.allowance b.marks.m b.width ≤ b.limit := by
  let N := b.y.x.N + b.n
  have hN : 16 ≤ N := b.y.x.min_size.trans (Nat.le_add_right _ _)
  have hn : b.n ≤ N ^ 4 := (Nat.le_add_left _ _).trans (Nat.le_self_pow (by decide) _)
  have hm : b.M.m ≤ 26 * Nat.clog 2 N + 1 := by
    have h := b.y.z.toState.width_uniform
    exact (Combine.clusters b.y.hd b.actionOn b.fixed b.p b.y.z.columns).trans
      ((show 2 * (b.y.z.columns.map Column.count).sum + 1 ≤
        26 * Nat.clog 2 b.y.x.b + 1 by omega).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _
          (Nat.clog_mono_right 2 (b.y.x.rows.trans (Nat.le_add_right _ _)))) _))
  have ha := Radical.area hN hn hm
    (Radical.narrow_le (d := b.y.d) (a := Row.Enumeration.familyExponent))
  change Label.allowance (b.M.m + b.M.m) b.width ≤ _
  apply le_trans _ (Nat.pow_le_pow_left ha 2)
  rw [Label.allowance,Label.allowance,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold width; omega)

end Point

namespace FixedRow

variable {α : Type} {Γ : Context α} {b : α → Point} (h : FixedRow Γ b)
include h

theorem bound : Num Γ (fun i => (b i).limit) :=
  let c := areaCap Row.Enumeration.familyExponent
  Cap.fixed_power ((Cap.fixed_power h.data.scale c.param).mul
    (Cap.fixed_power (h.data.measure.add h.n) c.size)) 2

theorem width : Num Γ (fun i => (b i).width) :=
  Atom.General.max_num
    (Cap.log_num (Cap.fixed_power h.data.scale (Simple.sparseExponent Row.Enumeration.familyExponent 0 + 1)))
    ((Num.const Γ 20).mul ((Num.const Γ 1).add (Cap.log_num h.n)))

theorem tags : Num Γ (fun i => (b i).tags) :=
  Atom.General.max_num h.degree h.width

theorem unit : Affine.Single.Marked Γ (fun i => (b i).pulled) (fun _ => 1) := by
  have id : Scan.Table Γ (fun i => ((b i).z.D.project 1).val) := by
    simp only [map_one]
    exact Scan.Table.identity h.data.size
  exact Pad.moved (fun i => (b i).z.D.project) (fun _ => 1)
    (h.marked (fun i => (b i).z.D.project 1) id)

theorem length_marks : Num Γ (fun i => (b i).marks.n) :=
  h.unit.n.add (Pad.extra h.unit h.tags)

theorem parent : Word Γ (fun i =>
    (Codec.nat.vector _).put (fun j => ((b i).marks.layer.parent j).val)) :=
  Restrict.vector_word (c := fun _ => Codec.nat)
    (f := fun i j => ((b i).marks.layer.parent j).val) h.length_marks
    (Pad.parent h.unit h.data.degree h.tags).put

theorem mask : Word Γ (fun i => List.ofFn fun j => decide (j ∈ (b i).marks.active)) :=
  First.Direct.Mask.bits (p := fun i j => j ∈ (b i).marks.active)
    h.length_marks (Pad.active h.unit h.tags)

theorem points :
    Scan.Batch Γ (fun i => (b i).z.base.gens.map ((b i).z.base.action.prod
      (b i).marks.points.toPerm)) := by
  let s := fun i => (b i).z.base.gens
  let f := fun i => ⇑(b i).z.base.action
  let g := fun i => ⇑(b i).marks.points.toPerm
  let q := fun i t => ((b i).z.D.project t).val
  let n := fun i => (s i).length
  have hs := Atom.Probe.count (l := s) (f := f) h.home.gens
  have src : PermList Γ (fun i => (s i).map (q i)) := by
    refine Word.congr h.raw (fun i => ?_)
    apply congrArg (Codec.permutation _).list.put
    exact List.map_map
  have read := Atom.Probe.entries (l := s) (f := q) src h.data.size
  let elem := fun j : Σ i, Fin (n i) => (s j.1).get j.2
  have ex := h.weaken (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
  have labels := ex.marked (fun j => (b j.1).z.D.project (elem j)) read
  have table := Pad.motion (Pad.moved (fun j => (b j.1).z.D.project) elem labels)
    (h.tags.liftFin n)
  exact First.Direct.Extension.paired s f g h.home.size h.length_marks h.home.gens
    (Atom.Probe.mapTables (l := s) g hs table)

end FixedRow

end GI.Quartic.TableRAM.Lifted.Cover
