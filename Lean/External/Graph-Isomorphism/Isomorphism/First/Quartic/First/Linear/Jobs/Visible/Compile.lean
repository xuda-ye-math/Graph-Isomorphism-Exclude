module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Cases

@[expose] public section

/-!
# Combining visible ordinary and auxiliary routines

Auxiliary dispatch costs at most six additional steps. The local
routine is allowed the same scale credit as the ordinary routine.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Visible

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

variable (f : R.ShortAnswers t.rules) (he : R.Exact) (hm : 0 < R.taskMass)
    (m : ℕ) (code : Kind → Block) (C r : ℕ)

theorem extra_local (N : ℕ)
    (hn : Kernels.credit (installed I S h T compare) f he hm ≤ N)
    (cases : Cases I (installed I S h T compare) f m code
      (reached I S h T compare f he hm) (C * N ^ r)) :
    ∀ z : (extraJobs R t e hd k).Job, reached I S h T compare f he hm z →
      (visibleWire R t e hd k).Local (installed I S h T compare) f (.inr z) m d
        (switch code) ((auxWire R t e hd k).input z) ((6+C) * N ^ r) := by
  intro z hz
  have hp : 1 ≤ N := by unfold Kernels.credit Kernels.limit at hn; omega
  exact install _ _ _ _ _ _ rfl rfl C r N hp (cases.all z hz)

theorem handles (ordinary : Block) (A b : ℕ)
    (ho : ∀ N, Kernels.credit (installed I S h T compare) f he hm ≤ N →
      ∀ y : Mixed.Ticket R e,
        Reach (installed I S h T compare) f (Kernels.root R e _ he hm) (.inl y) →
        (visibleWire R t e hd k).Local (installed I S h T compare) f (.inl y) m d
          ordinary (OrdinaryRAM.regularVisible R y) (A * N ^ b))
    (ha : ∀ N, Kernels.credit (installed I S h T compare) f he hm ≤ N →
      Cases I (installed I S h T compare) f m code (reached I S h T compare f he hm)
        (C * N ^ r)) :
    (combine ordinary code A b C r).Visible (auxWire R t e hd k)
      (installed I S h T compare) f he hm m :=
  fun N hn => ⟨ho N hn,extra_local I S h T compare f he hm m code C r N hn (ha N hn)⟩

end GI.Quartic.Large.Linear.Jobs.Visible
