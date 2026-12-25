module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Layout

@[expose] public section

/-!
# Physical access to an upper restriction

For each generator in the original scope read its image in the
row group, then use the computed marking on this element. This
converts the point action back to the original generator order
and does not require an oracle for a section of the projection.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ} {α : Type} {Γ : Context α}

theorem Seen.cell {b : α → Board r a} (h : Seen Γ b) (j k : ∀ i, Fin (b i).n)
    (hj : Num Γ (fun i => (j i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => (b i).z.place.wire ((b i).c (j i) (k i))) :=
  (Restrict.cell_word h.home.size h.n h.grid hj hk).congr
    (fun i => (b i).z.place.grid_get (b i).c _ _)

namespace FixedRow

variable {b : α → Point r a} (h : FixedRow Γ b) (aut : Family a)

include h

theorem motion :
    Scan.Batch Γ (fun i => (b i).z.base.gens.map
      ((b i).z.base.action.prod (b i).τ.toPerm)) :=
  First.Direct.Extension.paired (fun i => (b i).z.base.gens) (fun i => (b i).z.base.action)
    (fun i => (b i).τ.toPerm) h.home.size h.n h.home.gens h.action

include aut

theorem marks : Affine.Single.Marked Γ (fun i => (b i).M) (fun _ => 1) :=
  h.rows.marking aut (fun _ => 1) (Scan.Table.identity h.data.size)

theorem points :
    Scan.Batch Γ (fun i => (b i).z.base.gens.map ((b i).z.base.action.prod
      ((b i).M.points.comap (b i).z.D.project).toPerm)) := by
  let s := fun i => (b i).z.base.gens
  let f := fun i => ⇑(b i).z.base.action
  let g := fun i => ⇑((b i).M.points.comap (b i).z.D.project).toPerm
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
  have labels := ex.rows.marking aut (fun j => (b j.1).z.D.project (elem j)) read
  have table : Scan.Table (Γ.bindFin n) (fun j => g j.1 (elem j)) := by
    apply Scan.table labels.n
    apply labels.move.congr
    intro j
    simp only [g,RightAction.toPerm_apply,RightAction.comap,map_inv]
    rfl
  exact First.Direct.Extension.paired s f g h.home.size (h.marks aut).n h.home.gens
    (Atom.Probe.mapTables (l := s) g hs table)

theorem access : Labelled.Interpreter.Access Γ (fun i => (b i).problem) := by
  have m := h.marks aut
  refine ⟨⟨h.data.degree,h.home.size,m.n,m.m,h.n,h.start,Num.const _ 3,
    h.width,h.bound,?_,?_,h.points aut,h.motion,?_⟩,h.home.ambient⟩
  · exact Restrict.vector_word (c := fun _ => Codec.nat)
      (f := fun i j => ((b i).M.layer.parent j).val) m.n m.parent.put
  · exact First.Direct.Mask.bits (p := fun i j => j ∈ (b i).M.active) m.n m.active
  · intro β Δ e inc j k hj hk
    exact (h.toSeen.weaken inc).cell j k hj hk

theorem run (live : Permit Γ (fun i => (b i).z.place) (fun i => (b i).command)) :
    RunsAt Γ (fun i => (b i).z.place) (fun i => (b i).command) := by
  have port : Labelled.Live Γ (fun i => (b i).problem) := by
    refine live.restrict (fun i => (b i).problem.active) (fun i q hq => ?_)
    change q ∈ (b i).z.place.log (b i).command
    rw [(b i).requests]
    exact hq
  have prog := Labelled.Clusters.solver _ (h.access aut) port
  exact prog.congr (fun i => congrArg (List.flatMap (b i).z.x.script) (b i).requests.symm)
    (fun i => (b i).response.symm)

end FixedRow


end GI.Quartic.TableRAM.Primitive.Abelian

