module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Support
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Numbering

@[expose] public section

/-!
# From supporter tests to the numbered site of a component

The point roster uses the original ordering of the permutation cover.
Both the support cardinality and the restriction map are read from the
resulting word. In particular no choice of a finite enumeration occurs.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.First.Image

namespace Source

variable (s : Source) (a : s.Label)

def siteMap (k : Fin (s.support a)) : Fin s.x.u.degree :=
  ((s.scan.siteNumber a).symm k).val

theorem siteMap_injective : Function.Injective (s.siteMap a) := by
  intro x y he
  exact (s.scan.siteNumber a).symm.injective (Subtype.ext he)

theorem siteMap_indices :
    Numbering.indices (s.siteMap a) =
    Codec.nat.list.put (((List.finRange s.x.u.degree).filter
      (fun p => s.scan.test a (s.x.F.owner p))).map Fin.val) := by
  let l := s.scan.site a
  let e := fun p : (s.task.localPoints s.x.F s.q.inside s.active).Site a => p.val.val
  change Codec.nat.list.put (List.ofFn (e ∘ l.get)) = _
  rw [← List.map_ofFn,List.ofFn_get]
  apply congrArg Codec.nat.list.put
  dsimp only [l,GI.Abelian.Types.Layer.LocalPoints.Scan.site]
  erw [List.map_map]
  exact List.attach_map_val (l := s.scan.keep a) (f := Fin.val)

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem liftFin (k : α → ℕ) :
    Fields (Γ.bindFin k) (fun z => u z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

variable (a : ∀ i, (u i).Label) (ha : Word Γ (fun i => (u i).projection (a i)))
include ha

theorem siteMap :
    Word Γ (fun i => Numbering.indices ((u i).siteMap (a i))) := by
  let n := fun i => (u i).x.u.degree
  have ht := (h.liftFin n).incident (fun z => a z.1) (ha.liftFin n) Sigma.snd (Num.finIndex Γ n)
  exact (Numbering.filtered
    (fun i p => (u i).scan.test (a i) ((u i).x.F.owner p)) h.size ht).congr
      fun i => ((u i).siteMap_indices (a i)).symm

theorem support : Num Γ (fun i => (u i).support (a i)) :=
  Numbering.size (fun i => (u i).siteMap (a i)) (h.siteMap a ha)

end Fields


end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
