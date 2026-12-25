module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Packet
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Stabilizer

@[expose] public section

/-!
# The exact vector query for one ordered pair

The child root list is the original reduced kernel in its original order.
Both query vectors are computed in the ambient frame and projected using
the same label. The second uses the inverse of the selected alignment.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra.Transport GI.Abelian.Types

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G) [(listGroup s).Normal] (a : Labels N s)

theorem kernel_projection {Y : Type} (f : N.G → Y) :
    (kernelRows N s a).map (fun g => f g.val) = s.map f := by
  rw [kernelRows,asMembers,List.map_map,List.map_map]
  exact List.attach_map_val (l := s) (f := f)

end GI.Vector.Affine.Frame.Types

namespace GI.Quartic.Large.Linear.Jobs.Transport

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.Faithful
open GI.Vector.Homogeneous GI.Vector.Affine.Frame.Types GI.Abelian.Types
open scoped IsMulCommutative

variable {α : Type} {Γ : Formula.Context α} {d p u w t measure : α → ℕ}
    [∀ i, Fact (p i).Prime] {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0} (p i) (P i) (d i)}
    {f : ∀ i, (M i).G →* Perm (Fintype.card (P i))}
    {z : ∀ i, GI.Vector.Affine.Job (M i)}
    (h : Affine.Data Γ (M := M) f z) (v : ∀ i, Affine.Descent.View (M i) (f i))

variable (s : ∀ i, List (M i).G) [∀ i, (listGroup (s i)).Normal]
    (hs : ∀ i, (M i).action.Simple) (hn : ∀ i, 0 < (M i).dimension)
    (hc : Num Γ (fun i => (roster (M i) (s i) (hs i) (hn i)).length))
    (a : ∀ i, Labels (M i) (s i))
    (ha : Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests (a i).val.val))

include h v hc ha

theorem forPair (b : ∀ i, Labels (M i) (s i))
    (hb : Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests (b i).val.val))
    (top : ∀ i, (M i).G →* Perm (t i))
    (A : ∀ i, Relative (frame (M i) (s i) (hs i) (hn i) (a i)) (u i) (w i) (t i))
    (out : ∀ i, (A i).output = (top i).comp (stabilizer (a i)).subtype)
    (roots : ∀ i, (A i).roots = kernelRows (M i) (s i) (a i))
    (x y : ∀ i, (M i).V) (hm : Num Γ measure) (hw : Num Γ w) (ht : Num Γ t)
    (ho : PermList Γ (fun i => (M i).gens.map (top i)))
    (hl : PermList Γ (fun i => (frame (M i) (s i) (hs i) (hn i) (a i)).gens.map
      (A i).localPart))
    (hr : PermList Γ (fun i => (s i).map (f i)))
    (hx : Word Γ (fun i => Elimination.row (M i).coords.tests (x i)))
    (hy : Word Γ (fun i => Elimination.row (M i).coords.tests (y i))) :
    Word Γ (fun i => vectorWord (frame (M i) (s i) (hs i) (hn i) (a i)) (A i) (measure i)
      (GI.Abelian.Types.column (a i) (x i))
      (wanted (a i) (align (M i) (s i) (hs i) (hn i) (a i) (b i)) (y i))) := by
  let r := fun i => componentRestriction (M i) (s i) (hs i) (hn i) (a i)
  have hrData := h.typeRecord v s hs hn hc a ha
  have rx := h.typeColumn s a ha x hx
  have ry := h.typeWanted v s hs hn hc a ha b hb y hy
  have hr' : PermList Γ (fun i => (A i).roots.map ((f i).comp (r i).embed)) := by
    apply Word.congr hr
    intro i
    dsimp only
    rw [roots]
    exact congrArg (Codec.permutation _).list.put
      (kernel_projection (M i) (s i) (a i) (f i)).symm
  exact fromRestriction h v r hrData top A out
    (fun i => GI.Abelian.Types.column (a i) (x i))
    (fun i => wanted (a i) (align (M i) (s i) (hs i) (hn i) (a i) (b i)) (y i))
    hm hw ht ho hl hr' rx ry

end GI.Quartic.Large.Linear.Jobs.Transport
