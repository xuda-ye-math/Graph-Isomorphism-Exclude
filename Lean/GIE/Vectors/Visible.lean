module

public import GIE.Vectors.All
public import GIE.Vectors.Positive
public import GIE.Vectors.ArrowWord

@[expose] public section

/-! # Visible rows and restrictions in the original coordinates -/

noncomputable section
namespace GIE.Vectors.Query

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Labels GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.FiniteAlgebra GI.LogSquared.ModuleTest GIE.Machine

variable {α : Type} {Γ : Context α} {z : α → Query}

def input (q : Query) :=
  Codec.nat.put q.d ++ pair (Affine.packet q.act (Affine.Principal.zeroJob q.N))
    (pair (Elimination.row q.N.coords.tests q.source) (Elimination.row q.N.coords.tests q.target))

structure Read (Γ : Context α) (z : α → Query) : Prop where
  degree : Num Γ (fun i => (z i).d)
  data : Affine.Data Γ (M := fun i => (z i).N)
    (fun i => (z i).act) (fun i => Affine.Principal.zeroJob (z i).N)
  source : Word Γ (fun i => Elimination.row (z i).N.coords.tests (z i).source)
  target : Word Γ (fun i => Elimination.row (z i).N.coords.tests (z i).target)

theorem read (h : Word Γ (fun i => (z i).input)) : Read Γ z := by
  obtain ⟨hd,w⟩ := readNat h
  obtain ⟨hx,v⟩ := readPair w
  obtain ⟨hs,ht⟩ := readPair v
  exact ⟨hd,Affine.Data.read hx,hs,ht⟩

def Screen.code {q : Query} (r : q.Screen) := Elimination.rows q.N.coords.tests r.rows

theorem Screen.tensor {q : Query} (r : q.Screen) :
    Affine.matrices r.frame = Codec.nat.list.list.list.put (q.N.gens.map fun g =>
      (r.rows.map (q.N.action.act g)).map (Affine.values q.N.coords)) := by
  apply congrArg Codec.nat.list.list.list.put
  apply List.map_congr_left
  intro g _
  have e := congrArg (List.map (q.N.action.act g))
    (Coordinates.innerRows_map r.rows r.U (le_refl _))
  rw [List.map_map] at e
  have eq : (Affine.images r.frame g).map r.U.subtype = r.rows.map (q.N.action.act g) := by
    unfold Affine.images
    erw [List.map_map]
    exact e
  rw [← eq]
  erw [List.map_map (g := Affine.values q.N.coords)]
  apply List.map_congr_left
  exact fun v _ => Affine.Change.inside_values q.N.coords r.rows v

namespace Read
variable (h : Read Γ z)
include h

theorem write : Word Γ (fun i => (z i).input) :=
  h.degree.put.append (writePair h.data.write (writePair h.source h.target))

theorem present : Present Γ (fun i => (z i).group) :=
  ⟨h.degree,h.data.degree,h.data.perms⟩

theorem reindex {β : Type} (e : β → α) :
    Read (Γ.reindex e) (fun b => z (e b)) :=
  read (h.write.reindex e)

theorem restriction (r : ∀ i, (z i).Screen) (hr : Word Γ (fun i => (r i).code)) :
    Affine.Data Γ (M := fun i => (r i).frame) (fun i => (z i).act)
      (fun i => Affine.Principal.zeroJob (r i).frame) := by
  let n := fun i => (z i).N.gens.length
  have d := h.data
  refine ⟨d.prime,d.degree,?_,d.perms,?_,?_,?_,?_⟩
  · exact d.width.congr fun i => ((z i).N.coords.cut_lengths (r i).rows).2.2.1.symm
  · exact hr.congr fun i => (Affine.Change.inside_basis _ _).symm
  · apply d.offsets.congr
    intro i
    change _ = Elimination.rows ((z i).N.coords.inside (r i).rows).tests
      ((z i).N.gens.map (fun _ => (0 : (r i).U)))
    rw [Affine.Change.inside_rows,List.map_map]
    rfl
  · have im := (d.liftFin n).image Sigma.snd (Num.finIndex Γ n)
    have a := Affine.Change.on_rows (d.liftFin n)
      (fun t => (z t.1).N.gens.get t.2) (fun t => (r t.1).rows) im (hr.liftFin n)
    have b := Affine.collect Codec.nat.list.list (fun i => (z i).N.gens)
      (fun i g => ((r i).rows.map ((z i).N.action.act g)).map (Affine.values (z i).N.coords))
      d.count a
    exact b.congr fun i => (r i).tensor.symm
  · exact d.target.congr fun i => (Affine.Change.inside_row (z i).N.coords (r i).rows 0).symm

end Read

end GIE.Vectors.Query
