module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Program

@[expose] public section

/-!
# Reading the empty-interval test

The test is subgroup inclusion on the computed radical endpoint.
When the interval is nonempty the solver uses exactly the tree
already encoded by the series word. No alternative refinement is
chosen on this branch.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open Labelled.Subsets (Place Permit RunsAt)
open GI.Vector.Homogeneous.Terminal


namespace Ground

variable (z : Ground)

abbrev Path := Fixed.Quartic.Interval z.y.x z.y.z.base
abbrev trivial := z.y.z.base.group ≤ (Node.bot z.y.x).group

def tree (p : z.Path) (h : ¬ z.trivial) : Prefix (Node.bot z.y.x) z.y.z.base :=
  match p with
  | .empty e => False.elim (h e)
  | .nonempty T => T

theorem empty (p : z.Path) (h : z.trivial) : p = .empty h := by
  cases p with
  | empty => rfl
  | nonempty T => exact False.elim (T.strict.not_ge h)

theorem strict (p : z.Path) (h : ¬ z.trivial) : p = .nonempty (z.tree p h) := by
  cases p with
  | empty e => exact False.elim (h e)
  | nonempty => rfl

def chain (p : z.Path) : z.At (Node.bot z.y.x) :=
  Row.Enumeration.chain (x := z.y.x) z.D z.S z.rate z.t z.y.hd z.hk z.y.aut z.y.z p

end Ground

namespace Seen

variable {α : Type} {Γ : Context α} {b : α → Board} (h : Seen Γ b)
    (p : ∀ i, (b i).z.Path)
    (hb : ∀ i, (Node.bot (b i).z.y.x).group.comap (b i).z.D.project ≤ (b i).τ.toPerm.ker)

include h

theorem empty (ht : ∀ i, (b i).z.trivial)
    (port : Permit Γ (fun i => (b i).z.place)
      (fun i => (b i).z.chain (p i) (b i).τ (hb i) (b i).c)) :
    RunsAt Γ (fun i => (b i).z.place)
      (fun i => (b i).z.chain (p i) (b i).τ (hb i) (b i).c) := by
  have eq := funext fun i => (b i).z.empty (p i) (ht i)
  rw [eq] at port ⊢
  exact h.upper (fun i => (Subgroup.comap_mono (ht i)).trans (hb i)) port

theorem strict (ht : ∀ i, ¬ (b i).z.trivial)
    (hs : Word Γ (fun i => First.Quartic.series (p i)))
    (port : Permit Γ (fun i => (b i).z.place)
      (fun i => (b i).z.chain (p i) (b i).τ (hb i) (b i).c)) :
    RunsAt Γ (fun i => (b i).z.place)
      (fun i => (b i).z.chain (p i) (b i).τ (hb i) (b i).c) := by
  have eq := funext fun i => (b i).z.strict (p i) (ht i)
  rw [eq] at hs port ⊢
  let s : ∀ i, Traversal.Start (b i).z :=
    fun i => ⟨⟨_,(b i).τ,(b i).c,(b i).small⟩,hb i,(b i).z.tree (p i) (ht i)⟩
  exact Traversal.run h.toReady s hs h.packet port

theorem test : Num Γ (fun i => bit (b i).z.trivial) := by
  have top : Image.Given Γ (fun i => (b i).z.y.x) (fun i => (b i).z.y.z.base) :=
    (Affine.Refine.split_node (U := fun i => (b i).z.y.z.base) h.data.size h.profile).1
  exact h.data.toData.included top (Image.Data.bottom Γ _)

theorem chain (hs : Word Γ (fun i => First.Quartic.series (p i)))
    (port : Permit Γ (fun i => (b i).z.place)
      (fun i => (b i).z.chain (p i) (b i).τ (hb i) (b i).c)) :
    RunsAt Γ (fun i => (b i).z.place)
      (fun i => (b i).z.chain (p i) (b i).τ (hb i) (b i).c) := by
  apply Plays.cases h.test
  · let e := @Subtype.val α (fun i => (b i).z.trivial)
    have sub := h.weaken (e := e) (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩
    exact sub.empty (fun i => p (e i)) (fun i => hb (e i)) (fun i => i.property)
      (port.reindex e)
  · let e := @Subtype.val α (fun i => ¬ (b i).z.trivial)
    have sub := h.weaken (e := e) (Δ := Γ.reindex e) ⟨id,fun _ _ => rfl⟩
    exact sub.strict (fun i => p (e i)) (fun i => hb (e i)) (fun i => i.property)
      (hs.reindex e) (port.reindex e)

end Seen


end GI.Quartic.TableRAM.Lifted.Cover
