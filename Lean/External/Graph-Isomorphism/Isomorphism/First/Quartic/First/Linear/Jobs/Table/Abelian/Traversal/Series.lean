module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Traversal.Batch

@[expose] public section

/-!
# Induction over the chief series

The machine consumes only the flattened series. At a join the
high subtree supplies the continuation for the low subtree, and
the two cost multipliers combine by the index formula.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian.Traversal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

open GI.RAM.First.Quartic.LabelStack
open GI.RAM.First.Labels (pair readPair writePair)
open Labelled

variable {r : Rates} {a : ℕ}

variable {z : Ground r a} {N t : ℕ} {B U : Node z.y.x}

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

theorem descend (h : Limits z N) (M : Merge z.wide.x.r z.y.d)
    (T : Prefix B U) (hu : U.group ≤ z.y.z.base.group) (xs : Path z)
    (fit : Fits z N B (Affine.chain T ++ xs))
    (D : z.At U) (short : z.Short (B := U) D)
    (recurs : Route z N U xs D t) (ht : 1 ≤ t) :
    Route z N B (Affine.chain T ++ xs) (T.run z.D z.S z.t z.wide.hd M D) (B.width U^6*t) := by
  induction T generalizing t xs with
  | @one B U he =>
    intro p hb hn
    let u : Round z := ⟨p,B,U,he,hu,xs⟩
    exact u.stage D h hn fit short recurs M hb ht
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
    exact high.compressed z.D z.S z.t z.wide.hd M D z.f short

theorem prefix_route (h : Limits z N) (M : Merge z.wide.x.r z.y.d)
    (fit : Fits z N (Node.bot z.y.x) (Affine.chain z.y.tree)) :
    Route z N (Node.bot z.y.x) (Affine.chain z.y.tree)
      (z.y.tree.run z.D z.S z.t z.wide.hd M z.upper)
      ((Node.bot z.y.x).width z.y.z.base ^ 6 * 1) := by
  have hw : Fits z N (Node.bot z.y.x) (Affine.chain z.y.tree ++ []) := by
    rwa [List.append_nil]
  have route := descend h M z.y.tree le_rfl [] hw z.upper
    (Prefix.upper_compact z.D z.S z.rate z.t z.y.hd z.y.aut z.y.z z.f)
    (upper_route h (fits_suffix _ _ hw)) (le_refl 1)
  rwa [List.append_nil] at route


end GI.Quartic.TableRAM.Primitive.Abelian.Traversal

