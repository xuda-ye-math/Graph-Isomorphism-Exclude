module

public import Isomorphism.SingleExponential.Auxiliary.Central.Choice
public import Isomorphism.SingleExponential.Auxiliary.Central.Signed

@[expose] public section

/-!
# Signed lifts on a displayed subgroup of the two-correction problem

Obtain the subgroup generators' lifts from the original input by
projective evaluation, then compute a signed matrix at the required
label using those lifts. Both sifts use the original letter order.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Job

variable (j : Job) (K : Subgroup j.G) [Finite K] (hs : Forest.Series K)

abbrev restriction : Lifts.Problem where
  s := j.liftSpace
  v := j.ordered.restrict K
  ρ := j.q.P.D.action.comap K.subtype
  one := fun x => j.q.P.D.one x
  finite := inferInstanceAs (Finite K)
  hs := hs

theorem restriction_act :
    (j.restriction K hs).v.act = j.u.comp K.subtype :=
  congrArg (fun f : j.G →* Perm j.degree => f.comp K.subtype) j.ordered_act

end Job

namespace Read

variable {α : Type} {Γ : Formula.Context α} {x : α → Job} (h : Read Γ x)

include h

theorem signed (hd : Num Γ (fun i => (x i).degree))
    (K : ∀ i, Subgroup (x i).G) [∀ i, Finite (K i)] (hs : ∀ i, Forest.Series (K i))
    (s : ∀ i, List (K i)) (top : ∀ i, listGroup (s i) = ⊤)
    (hl : PermList Γ (fun i => (s i).map ((x i).u.comp (K i).subtype)))
    (g : ∀ i, K i) (hg : Scan.Table Γ (fun i => (x i).u (g i).val)) :
    Word Γ (fun i => (x i).op (((x i).signed (K i) (hs i)).matrix (g i))) := by
  let P := fun i => (x i).restriction (K i) (hs i)
  let u := fun i (k : K i) => (x i).choice.matrix k.val
  refine Lifts.signed P h.liftSpace hd s top ?_ u (fun i k => (x i).choice.valid k.val) ?_ g ?_
  · apply Word.congr hl
    intro i
    exact congrArg (Codec.permutation (x i).degree).list.put
      (congrArg (fun f : K i →* Perm (x i).degree => (s i).map f)
        ((x i).restriction_act (K i) (hs i)).symm)
  · let m := fun i => (s i).length
    have he := Atom.Probe.entries (l := s) (f := fun i => (x i).u.comp (K i).subtype) hl hd
    exact choice (x := fun z : Σ i, Fin (m i) => x z.1) (h.liftFin m) (hd.liftFin m)
      (fun z => ((s z.1).get z.2).val) he
  · apply Word.congr hg
    intro i
    exact congrArg (Codec.permutation (x i).degree).put
      (DFunLike.congr_fun ((x i).restriction_act (K i) (hs i)).symm (g i))

end Read

end GI.RAM.Auxiliary.SingleExponential.Double
