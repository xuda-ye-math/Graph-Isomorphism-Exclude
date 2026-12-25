module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Cases
public import Isomorphism.First.Quartic.Ordinary.Residual.Kernels

@[expose] public section

/-!
# Dispatch on the installed mixed program

For the branch program built from the actual inputs, both the query
and the visits of an auxiliary node reduce to the corresponding
entry of Inputs.run. Thus the six local cases and the separate ordinary
routine suffice to implement the two physical kernels.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

open GI.RAM GI.Quartic.OrdinaryRAM
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

variable (I : Inputs R t e hd k (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e))
    {table q : Rules} (S : Core t hd k) (h : Bounds t e table q)
    (T : ConfinedEquations hd k q)
    (compare : ∀ (y : Mixed.Ticket R e)
      (go : Mixed.Respond R t e (extraJobs R t e hd k) (.inl y)), Supplier go S table y.frame)

abbrev installed : Plan R t e hd k :=
  GI.Faithful.Ordinary.Frame.Enumeration.program S h T
    ({ toAddresses := I.addresses, compare := compare } : Handlers R S e table)

def combine (ordinary : Block) (code : Kind → Block) (A b C r : ℕ) : Kernels :=
  ⟨ordinary,switch code,A,b,6+C,r⟩

variable (f : R.ShortAnswers t.rules) (he : R.Exact) (hm : 0 < R.taskMass)
    (m : ℕ) (code : Kind → Block) (C r : ℕ)

abbrev reached (z : (extraJobs R t e hd k).Job) :=
  Reach (installed I S h T compare) f (Kernels.root R e _ he hm) (.inr z)

theorem extra_local (N : ℕ)
    (hn : Kernels.limit (installed I S h T compare) f he hm ≤ N)
    (cases : Cases I (installed I S h T compare) f m code
      (reached I S h T compare f he hm) (C * N ^ r)) :
    ∀ z : (extraJobs R t e hd k).Job, reached I S h T compare f he hm z →
      (mixedWire R t e hd k).Local (installed I S h T compare) f (.inr z) m d
        (switch code) ((auxWire R t e hd k).input z) ((6+C) * N ^ r) := by
  intro z hz
  have hp : 1 ≤ N := by unfold Kernels.limit at hn; omega
  exact install _ _ _ _ _ _ rfl rfl C r N hp (cases.all z hz)

theorem handles (ordinary : Block) (A b : ℕ)
    (ho : ∀ N, Kernels.limit (installed I S h T compare) f he hm ≤ N →
      ∀ y : Mixed.Ticket R e,
        Reach (installed I S h T compare) f (Kernels.root R e _ he hm) (.inl y) →
        (mixedWire R t e hd k).Local (installed I S h T compare) f (.inl y) m d
          ordinary (OrdinaryRAM.regular R y) (A * N ^ b))
    (ha : ∀ N, Kernels.limit (installed I S h T compare) f he hm ≤ N →
      Cases I (installed I S h T compare) f m code (reached I S h T compare f he hm)
        (C * N ^ r)) :
    (combine ordinary code A b C r).Handles (auxWire R t e hd k)
      (installed I S h T compare) f he hm m :=
  fun N hn => ⟨ho N hn,extra_local I S h T compare f he hm m code C r N hn (ha N hn)⟩

end GI.Quartic.Large.Linear.Jobs
