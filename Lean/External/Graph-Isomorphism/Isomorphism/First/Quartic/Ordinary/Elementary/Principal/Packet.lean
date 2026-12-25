module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Transfer
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Columns
public import GIMachine.Quartic.Affine.Principal.Restriction
public import GIMachine.Quartic.Affine.Principal.Record

@[expose] public section

/-!
# Exact serialization of a homogeneous vector child

The two auxiliary action columns can have kernels. The top column on a
restriction is obtained from the original generators by paired lifting.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Transport

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.Faithful
open GI.Vector.Homogeneous

variable {α : Type} {Γ : Formula.Context α} {d p u w t measure : α → ℕ}
    [∀ i, Fact (p i).Prime] {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0} (p i) (P i) (d i)}
    {f : ∀ i, (M i).G →* Perm (Fintype.card (P i))}
    {z : ∀ i, GI.Vector.Affine.Job (M i)}
    (h : Affine.Data Γ (M := M) f z) (view : ∀ i, Affine.Descent.View (M i) (f i))

include h view

theorem fromRelative (A : ∀ i, Relative (M i) (u i) (w i) (t i))
    (x y : ∀ i, (M i).V) (hs : Num Γ measure) (hw : Num Γ w) (ht : Num Γ t)
    (ho : PermList Γ (fun i => (M i).gens.map (A i).output))
    (hl : PermList Γ (fun i => (M i).gens.map (A i).localPart))
    (hr : PermList Γ (fun i => (A i).roots.map (f i)))
    (hx : Word Γ (fun i => Elimination.row (M i).coords.tests (x i)))
    (hy : Word Γ (fun i => Elimination.row (M i).coords.tests (y i))) :
    Word Γ (fun i => vectorWord (M i) (A i) (measure i) (x i) (y i)) :=
  (Data.fromAffine (X := fun i => Query.ofFrame (M i) (A i) (measure i) (x i) (y i))
    (f := f) (z := z) h view hs hw ht ho hl hr hx hy).word

theorem fromRestriction (r : ∀ i, (M i).Restriction)
    (rec : Affine.Principal.Recorded Γ f r)
    (top : ∀ i, (M i).G →* Perm (t i))
    (A : ∀ i, Relative (r i).child (u i) (w i) (t i))
    (out : ∀ i, (A i).output = (top i).comp (r i).embed)
    (x y : ∀ i, (r i).child.V) (hs : Num Γ measure) (hw : Num Γ w) (ht : Num Γ t)
    (ho : PermList Γ (fun i => (M i).gens.map (top i)))
    (hl : PermList Γ (fun i => (r i).child.gens.map (A i).localPart))
    (hr : PermList Γ (fun i => (A i).roots.map ((f i).comp (r i).embed)))
    (hx : Word Γ (fun i => Elimination.row (r i).child.coords.tests (x i)))
    (hy : Word Γ (fun i => Elimination.row (r i).child.coords.tests (y i))) :
    Word Γ (fun i => vectorWord (r i).child (A i) (measure i) (x i) (y i)) := by
  refine fromRelative rec.child (fun i => (view i).child (r i)) A x y hs hw ht ?_ hl hr hx hy
  have hp := Affine.TopOnly.Columns.forwardList f top (fun i => (M i).gens)
    (fun i => (view i).faithful) h.degree ht h.perms ho
    (fun i => (r i).child.gens) (fun i => (r i).embed)
    (fun i g => by rw [(M i).generated]; exact Subgroup.mem_top _) rec.child.perms
  apply Word.congr hp
  intro i
  dsimp only
  rw [out]
  rfl

end GI.Quartic.Large.Linear.Jobs.Transport
