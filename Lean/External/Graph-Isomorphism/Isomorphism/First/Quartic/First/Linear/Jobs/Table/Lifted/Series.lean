module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Batch

@[expose] public section

/-!
# Induction over the chief series

The machine consumes only the flattened series. At a join the
high subtree supplies the continuation for the low subtree, and
the two cost multipliers combine by the index formula.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open GI.Vector.Homogeneous.Terminal
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled
open Abelian.Traversal (steps steps_pos steps_mono trial_steps pay bill)

variable {z : Ground} {N t : ℕ} {B U : Node z.y.x}

theorem fits_suffix (T : Prefix B U) (xs : Path z)
    (fit : Fits z N B (Affine.chain T ++ xs)) : Fits z N U xs := by
  induction T generalizing xs with
  | one he =>
    simp only [Affine.chain,List.cons_append,List.nil_append] at fit
    unfold Fits endpoints names at fit ⊢
    rw [List.flatMap_cons,List.length_append] at fit
    exact (Nat.le_add_left _ _).trans fit
  | join low high il ih =>
    rw [Affine.chain,List.append_assoc] at fit
    exact ih xs (il _ fit)

theorem inside (hu : U.group ≤ z.y.z.base.group) : Group.IsSolvable U.group := by
  let _ := z.y.z.solvable
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hu)

theorem descend (h : Limits z N)
    (T : Prefix B U) (hu : U.group ≤ z.y.z.base.group) (xs : Path z)
    (fit : Fits z N B (Affine.chain T ++ xs))
    (D : z.At U) (short : z.Short (B := U) D)
    (recurs : Route z N U xs D t) (ht : 1 ≤ t) :
    Route z N B (Affine.chain T ++ xs) (Row.lower z.D z.S z.t z.place.hd T (inside hu) D) (B.width U^6*t) := by
  induction T generalizing t xs with
  | @one B U he =>
    intro p _ hn
    let u : Round z := ⟨p,B,U,he,hu,xs⟩
    exact u.stage D h hn fit short recurs ht
  | @join B V U low high il ih =>
    rw [Affine.chain,List.append_assoc]
    rw [← B.width_mul V U low.strict.le high.strict.le,mul_pow,Nat.mul_assoc]
    have next := ih hu xs (fits_suffix low _ (by
      rw [Affine.chain,List.append_assoc] at fit
      exact fit)) D short recurs ht
    have hv := V.two_le_width U high.strict
    have half : 1 ≤ V.width U^6*t :=
      Nat.mul_pos (Nat.pow_pos (show 0 < V.width U by omega)) ht
    apply il (high.strict.le.trans hu) _ _ _ _ next half
    · rw [Affine.chain,List.append_assoc] at fit
      exact fit
    exact Row.lower_compact z.D z.S z.t z.place.hd high (inside hu) D z.f short

theorem prefix_route (h : Limits z N) (T : Prefix (Node.bot z.y.x) z.y.z.base)
    (fit : Fits z N (Node.bot z.y.x) (Affine.chain T)) :
    Route z N (Node.bot z.y.x) (Affine.chain T)
      (Row.lower z.D z.S z.t z.place.hd T z.y.z.solvable z.upper)
      ((Node.bot z.y.x).width z.y.z.base ^ 6 * 1) := by
  have hw : Fits z N (Node.bot z.y.x) (Affine.chain T ++ []) := by
    rwa [List.append_nil]
  have route := descend h T le_rfl [] hw z.upper
    z.upper_compact
    (upper_route h (fits_suffix _ _ hw)) (le_refl 1)
  rwa [List.append_nil] at route

end GI.Quartic.TableRAM.Lifted.Cover.Traversal


