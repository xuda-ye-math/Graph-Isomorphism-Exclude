module

public import Isomorphism.SingleExponential.Auxiliary.Forest.Scan

@[expose] public section

/-!
# Testing admissibility of an orbit of patches

A patch spreads over several children and contains every child it
meets. A pair of patches is compatible if it is disjoint or nested.
These tests use just membership, inclusion and equality of masks.
-/

noncomputable section
namespace GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential
open First.Quartic.LabelScheme First.Affine.Chart.Letters TreeWire

private theorem full_iff {X : Type} (v r : Finset X) :
    (∀ a ∈ v, a ∈ r → v ⊆ r) ↔ Disjoint v r ∨ v ⊆ r := by
  constructor
  · intro h
    exact or_iff_not_imp_right.mpr fun hn => Finset.disjoint_left.mpr fun a hv hr =>
      hn (h a hv hr)
  rintro (hd|hs) _ hv hr
  · exact False.elim (Finset.disjoint_left.mp hd hv hr)
  exact hs

private theorem nested_iff {X : Type} (r s : Finset X) :
    (∀ a ∈ r, a ∈ s → r ⊆ s ∨ s ⊆ r) ↔ Disjoint r s ∨ r ⊆ s ∨ s ⊆ r := by
  constructor
  · intro h
    exact or_iff_not_imp_right.mpr fun hn => Finset.disjoint_left.mpr fun a hr hs =>
      hn (h a hr hs)
  rintro (hd|hs) _ hr ht
  · exact False.elim (Finset.disjoint_left.mp hd hr ht)
  exact hs

private theorem patch_iff {q : Instance} (T : Forest.Tree q.X) (p r : Finset q.X) :
    T.Patch p r ↔ p ∈ T.nodes ∧ r ⊂ p ∧
      ∀ a ∈ TreeOrder.children q T p, ¬ r ⊆ a ∧ (Disjoint a r ∨ a ⊆ r) := by
  simp only [TreeOrder.child,← full_iff]
  exact ⟨fun h => ⟨h.parent,h.below,fun a ha => ⟨h.spread _ ha,h.full _ ha⟩⟩,
    fun h => ⟨h.1,h.2.1,fun a ha => (h.2.2 a ha).1,fun a ha => (h.2.2 a ha).2⟩⟩

variable {α : Type} {Γ : Context α} (q : α → Instance)

theorem disjoint (u w : ∀ i, Finset (q i).X)
    (hu : Cover.Shown Γ (fun i => board (q i)) u)
    (hw : Cover.Shown Γ (fun i => board (q i)) w) :
    Num Γ (fun i => bit (Disjoint (u i) (w i))) :=
  (Cover.Shown.equal (Cover.Shown.diff hu hw) hu).congr fun _ =>
    congrArg bit (propext Finset.sdiff_eq_self_iff_disjoint)

theorem nested (u w : ∀ i, Finset (q i).X)
    (hu : Cover.Shown Γ (fun i => board (q i)) u)
    (hw : Cover.Shown Γ (fun i => board (q i)) w) :
    Num Γ (fun i => bit (∀ a ∈ u i, a ∈ w i → u i ⊆ w i ∨ w i ⊆ u i)) :=
  (either (disjoint q u w hu hw) (either (subset q u w hu hw)
    (subset q w u hw hu))).congr fun _ => congrArg bit (propext (nested_iff _ _).symm)

variable {q} {x : ∀ i, Frame history (q i)}

namespace Input

variable (v : Input Γ x)
include v

theorem patch (p r : ∀ i, Finset (q i).X)
    (hp : Cover.Shown Γ (fun i => board (q i)) p)
    (hr : Cover.Shown Γ (fun i => board (q i)) r) :
    Num Γ (fun i => bit ((tree (x i)).Patch (p i) (r i))) := by
  let l := fun i => TreeOrder.children (q i) (tree (x i)) (p i)
  let n := fun i => (l i).length
  let y := fun z : Σ i, Fin (n i) => q z.1
  let a := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  let s := fun z : Σ i, Fin (n i) => r z.1
  have h := children q _ p v.forest hp
  have ha := Archive.Visible.entries h
  have hs := hr.liftFin n
  have t := bit_and (bit_not (subset y s a hs ha))
    (either (disjoint y a s ha hs) (subset y a s ha hs))
  have all := every (l := l) (p := fun i u => ¬ r i ⊆ u ∧ (Disjoint u (r i) ∨ u ⊆ r i))
    (Archive.Visible.count h) t
  exact (bit_and (contains q _ v.forest p hp) (bit_and (strict q r p hr hp) all)).congr
    fun i => congrArg bit (propext (patch_iff (q := q i) _ _ _).symm)

theorem located (r : ∀ i, Finset (q i).X) (hr : Cover.Shown Γ (fun i => board (q i)) r) :
    Num Γ (fun i => bit (∃ p ∈ (tree (x i)).active (group (x i)), (tree (x i)).Patch p (r i))) := by
  let l := fun i => TreeOrder.nodes (q i) (tree (x i))
  let n := fun i => (l i).length
  let p := fun z : Σ i, Fin (n i) => (l z.1).get z.2
  have hp := Archive.Visible.entries v.nodes
  have u := v.liftFin n
  have t := bit_and (u.active p hp) (u.patch p (fun z => r z.1) hp (hr.liftFin n))
  apply (someEntry (l := l) (p := fun i a => a ∈ (tree (x i)).active (group (x i)) ∧
    (tree (x i)).Patch a (r i)) (Archive.Visible.count v.nodes) t).congr
  intro i
  apply congrArg bit
  apply propext
  exact ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,ha,h⟩ =>
    ⟨a,(TreeOrder.member _ _ _).mpr ((tree (x i)).active_node ha),ha,h⟩⟩

end Input
end GI.RAM.Auxiliary.SingleExponential.Adaptive.ForestRAM
