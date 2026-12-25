module

public import Isomorphism.Quartic.Affine.Advance.Abelian
public import GIMachine.SingleExponential.Affine.Advance.Arithmetic
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale
public import Isomorphism.SingleExponential.Affine.Induced.Padding
public import Isomorphism.SingleExponential.Affine.Seed.Flow

@[expose] public section

/-!
# Uniform RAM time of the abelian branch
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

theorem singleExponentialAbelianRoutine (i a : ℕ) :
    Descent.Routine (fun z : AbelianCase i => z.d) (fun z => z.singleExponentialCap)
      AbelianCase.argument (fun z => advanceCode z.u (z.step a)) := by
  intro α e k
  refine Seed.singleExponentialScaled (d := fun j => (e j).d) (N := fun j => (e j).N)
    i (fun j => (e j).argument) (fun j => advanceCode (e j).u ((e j).step a))
    (fun j => (e j).hd) (fun j => (e j).h.large) ?_
  intro Γ hx _ hw
  unfold AbelianCase.argument at hx
  obtain ⟨hk,hx⟩ := Fields.split hx
  obtain ⟨hl,hi⟩ := Fields.split hx
  unfold Descent.Problem.input at hi
  obtain ⟨hn,ht⟩ := Labels.readNat hi
  have h := Data.read ht
  have hc := Induced.visible_capacity_singleExponential i hw hn
  have hl' : Word Γ (fun j => Driver.frame (gens (e j).u (e j).L.lower) ++
      gens (e j).u (e j).L.upper) :=
    (hl.drop (Num.const _ 2)).congr (fun _ => rfl)
  let _ : ∀ j, Nontrivial (e j).M.V := fun j => (e j).M.dimension_pos_iff.mp (e j).hn
  exact abelianStep (a := fun _ => a) (R := fun j => (e j).d+2+Nat.clog 2 (e j).N)
    h (fun j => (e j).view) (fun j => (e j).M.commutant_field (e j).hs (e j).hn)
    (fun j => (e j).L) hk (Fields.split hl').2
    (Grade.singleExponentialAbelian (fun j => (e j).toLeaf) hc h.dimension)

end GI.RAM.First.Quartic.Inflation.Affine.Principal
