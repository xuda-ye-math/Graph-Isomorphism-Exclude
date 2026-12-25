module

public import Isomorphism.LogSquared.QuotientRAM.MapRead

@[expose] public section

/-! # Adjoining both kernels to the correlated lift graph -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

namespace Morphism
variable {k : ℕ} (d : Cover (Fin k))

def unionAct : c.group × d.group → Perm (m+k) :=
  (Atom.General.Paired.view (view c) (view d)).act

def graphList (F : Morphism c d) := c.mapGenerators d F.pairs

theorem graph_eq (F : Morphism c d) :
    (graphList c d F).map (unionAct c d) =
    F.pairs.map (unionAct c d) ++
    (c.relations.map (fun x => unionAct c d (x,1)) ++
      d.relations.map (fun y => unionAct c d (1,y))) := by
  simp only [graphList,Cover.mapGenerators,productGenerators,List.map_append,List.map_map]
  rfl

variable {α : Type} {Γ : Context α} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}
    (f : ∀ i, Morphism (u i) (v i)) (h : Data f Γ)
include h


theorem graph :
    PermList Γ (fun i => (graphList (u i) (v i) (f i)).map (unionAct (u i) (v i))) := by
  let a := fun i => view (u i)
  let b := fun i => view (v i)
  let l := fun i => (u i).relations
  let r := fun i => (v i).relations
  have hl := tables l h.source.relations
  have hr := tables r h.target.relations
  have nl := Atom.Probe.count (l := l) (f := fun i => (a i).act) hl
  have nr := Atom.Probe.count (l := r) (f := fun i => (b i).act) hr
  have left := Pairing.join a b l (fun _ x => x) (fun _ _ => 1)
    h.source.degree h.target.degree hl (Pairing.units b l h.target.degree nl)
  have right := Pairing.join a b r (fun _ _ => 1) (fun _ y => y)
    h.source.degree h.target.degree (Pairing.units a r h.source.degree nr) hr
  apply Word.congr (PermList.append (paired f h) (PermList.append left right))
  intro i
  exact congrArg (Codec.permutation (n i + q i)).list.put
    (graph_eq (u i) (v i) (f i)).symm

end Morphism

end GI.LogSquared.QuotientChief
end
