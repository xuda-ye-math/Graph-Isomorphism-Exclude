module

public import GIReduce.Bound.Enumeration.Ordinary.Attachment
public import GIReduce.Bound.Enumeration.Ordinary.Rates
public import GIReduce.Abelian.Types.Ordinary.Enumeration.Inputs

@[expose] public section

/-!
# Assembling the three ordinary services
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tables

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {find : Monomial} {hd : 5 ≤ d} {q : Rules}

namespace Prepared

structure Steps (R : Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ)
    (find : Monomial) where
  search : Search R t e find
  terminal : Terminal R t e
  attach : AttachmentActions R t e hd k (fullAttachments R t e)

variable {β : ℕ} [GI.Enumeration.Cells β]

def inputs (S : Core t hd k) (h : Bounds t e (lateTable t) (Top.rules t.rates))
    (ha : 126 ≤ t.a) (grant : Reserve.Grants t find q j) (steps : Steps R t e hd k find) :
    Inputs R t e hd k (fullAttachments R t e) :=
  Inputs.ofVectors _ S h.paths ha (h.late j)
    (homogeneous S h.paths grant steps.search steps.terminal) steps.attach

end Prepared

end GI.Faithful.Ordinary.Frame.Enumeration

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tables GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {r r₀ : Rates} {hd : 5 ≤ d} {q : Rules} {w₀ c₀ : Monomial}

variable {β : ℕ} [GI.Enumeration.Cells β]

def Prepared.withTables [method : GI.Vector.Affine.Job.Seed.Policy d]
    (S : Core t hd k) (h : Bounds t e (lateTable t) q)
    (ha : 126 ≤ t.a)
    (grant : Reserve.Grants t Relative.corePrice (Threshold.rate t r r₀ w₀ c₀) j)
    (get : Terminal.Enumeration.MatchProvider r d) (price : AffineSolve.Enumeration.Uniform d r r₀ w₀ c₀) :
    Prepared.Steps R t e hd k Relative.corePrice where
  search := Prepared.algorithm hd
  terminal := Threshold.fromTables S h.paths grant get price
  attach := FullAttachment.actions R S h ha FullAttachment.copies_at_root

namespace Model

open GI.Enumeration.Exact.Funding (Actions)

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors)
    (rows : ℕ → Rates) (r₀ : Rates) (w₀ c₀ : Monomial)
    (get : ∀ d, 5 ≤ d → Terminal.Enumeration.MatchProvider (rows d) d)
    (price : ∀ d, 5 ≤ d → AffineSolve.Enumeration.Uniform d (rows d) r₀ w₀ c₀)

def tableAt (d : ℕ) [method : GI.Vector.Affine.Job.Seed.Policy d] (hd : 5 ≤ d) :
    let b := budgeted base k Relative.corePrice (Threshold.work r₀ w₀ c₀) (tableCalls rows d)
      (AffineSolve.Enumeration.rates r₀)
    Active (plan b k) (width b k) hd k := by
  let b := budgeted base k Relative.corePrice (Threshold.work r₀ w₀ c₀) (tableCalls rows d)
    (AffineSolve.Enumeration.rates r₀)
  let S := core b k main hd
  refine Inputs.active (fun R => fullAttachments R (plan b k) (width b k)) ?_
  intro j R _ _
  let g := budgetGrants base k Relative.corePrice (Threshold.work r₀ w₀ c₀)
    (tableCalls rows d) (AffineSolve.Enumeration.rates r₀) j
  exact Prepared.inputs S (bounds b k) (enough b k) g
    (Prepared.withTables S (bounds b k) (enough b k) g (get d hd) (price d hd))

open scoped GI.Vector.Affine.Job.Seed.DirectTables

def tableActions :
    Actions base k Relative.corePrice (Threshold.work r₀ w₀ c₀) (AffineSolve.Enumeration.rates r₀)
      (tableCalls rows) :=
  fun d hd => tableAt base k main rows r₀ w₀ c₀ get price d hd

end Model
end GI.Faithful.Ordinary.Frame.Enumeration
