module

public import Isomorphism.LogSquared.QuotientRAM.MapGraph

@[expose] public section

/-! # Computing the full kernel and image above both denominators -/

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

open GI.RAM.QuarticProjection.Wide

variable {α : Type} {Γ : Context α} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}
    (f : ∀ i, Morphism (u i) (v i)) (h : Data f Γ)
include h


theorem kernel_list :
    PermList Γ (fun i => (f i).kernel.map (u i).group.subtype) := by
  apply data
  exact Joint.kernel (fun i => view (u i)) (fun i => view (v i))
    (fun i => graphList (u i) (v i) (f i)) h.source.degree h.target.degree (graph f h)

theorem image_list :
    PermList Γ (fun i => (f i).image.map (v i).group.subtype) := by
  let b := fun i => view (v i)
  have first := tables (fun i => (f i).pairs.map Prod.snd) h.images
  have count := Atom.Probe.count (l := fun i => (u i).relations)
    (f := fun i => (u i).group.subtype) h.source.relations
  have one := Pairing.units b (fun i => (u i).relations) h.target.degree count
  have last := tables (fun i => (v i).relations) h.target.relations
  apply data
  apply Word.congr (PermList.append first (PermList.append one last))
  intro i
  let a : (v i).group → Perm (q i) := (view (v i)).act
  change (Codec.permutation (q i)).list.put
    ((((f i).pairs.map Prod.snd).map a) ++
      ((u i).relations.map (fun _ => a 1) ++ (v i).relations.map a)) =
    (Codec.permutation (q i)).list.put ((f i).image.map a)
  simp only [image,Cover.imageList,GI.Paired.imageList,Cover.mapGenerators,productGenerators,
    List.map_append,List.map_map]
  rfl

end Morphism

end GI.LogSquared.QuotientChief
end
