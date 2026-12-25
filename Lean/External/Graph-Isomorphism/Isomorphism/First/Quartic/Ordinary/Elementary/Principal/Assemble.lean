module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Columns
public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Request

@[expose] public section

/-!
# Constructing the visible four-field vector header and generator rows

The original permutation, the top action, the support action and the
linear operator are zipped by their common generator index. The dimension
of a chosen simple constituent stays in the mathematical price proof.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Transport

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build (view)

variable {α : Type} {Γ : Formula.Context α} {X : α → Query}

private theorem heading (hp : Num Γ (fun i => (X i).p)) (hn : Num Γ (fun i => (X i).n))
    (hw : Num Γ (fun i => (X i).w)) (hv : Num Γ (fun i => (X i).v)) :
    Word Γ (fun i => Codec.nat.list.put (X i).header) := by
  apply ((Num.const Γ 4).put.append
    (hp.put.append (hn.put.append (hw.put.append hv.put)))).congr
  intro i
  simp only [Query.header,Codec.list,List.length_cons,List.length_nil,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

private theorem canonical (hn : Num Γ (fun i => (X i).n))
    (ord : ∀ i, (X i).N.points.Nodup) :
    Word Γ (fun i => Codec.nat.list.put (X i).points) := by
  let n := fun i => (X i).n
  have range := Word.tabulateFin hn (f := fun i j => Codec.nat.put j.val)
    (Num.finIndex Γ n).put
  apply (hn.put.append range).congr
  intro i
  have he : (X i).N.points.map (X i).N.number = List.finRange (n i) :=
    (view (X i).N (ord i)).points
  have h : (X i).points = (List.finRange (n i)).map Fin.val := by
    rw [← he,List.map_map]
    rfl
  rw [h,List.ofFn_eq_map]
  simp only [n,Codec.list,List.length_map,List.length_finRange,List.map_map,List.flatMap_def]
  rfl

theorem Columns.pack (h : Columns Γ X) :
    Word Γ (fun a => (rowCodec (X a).n (X a).w (X a).v).list.put (X a).rows) := by
  let l := fun a => (X a).N.gens
  have hg := Cursor.entries l (fun a => cover (X a).N)
    (fun a => Cursor.perm (X a).n) h.gens
  have ht := Cursor.entries l (fun a => (X a).A.output)
    (fun a => Cursor.perm (X a).v) h.tops
  have hl := Cursor.entries l (fun a => (X a).A.localPart)
    (fun a => Cursor.perm (X a).w) h.locals
  have hm := Cursor.entries l (fun a => (X a).matrix)
    (fun _ => Cursor.nat.list.list) h.actions
  have hn := Cursor.count (c := fun a => Codec.permutation (X a).n) l
    (fun a => cover (X a).N) h.gens
  exact Cursor.pack (c := fun a => rowCodec (X a).n (X a).w (X a).v)
    l (fun a => generator (X a).N (X a).A) hn (hg.append (ht.append (hl.append hm)))

theorem Columns.assemble (h : Columns Γ X)
    (ord : ∀ i, (X i).N.points.Nodup)
    (hs : Num Γ (fun i => (X i).measure))
    (hp : Num Γ (fun i => (X i).p)) (hn : Num Γ (fun i => (X i).n))
    (hw : Num Γ (fun i => (X i).w)) (hv : Num Γ (fun i => (X i).v))
    (hb : Word Γ (fun i => Codec.nat.list.list.put (X i).basis))
    (hr : PermList Γ (fun i => (X i).roots))
    (hx : Word Γ (fun i => Codec.nat.list.put (X i).source))
    (hy : Word Γ (fun i => Codec.nat.list.put (X i).target)) :
    Data Γ X :=
  ⟨hs,heading (X := X) hp hn hw hv,canonical (X := X) hn ord,hb,h.pack,hr,hx,hy⟩

end GI.Quartic.Large.Linear.Jobs.Transport
