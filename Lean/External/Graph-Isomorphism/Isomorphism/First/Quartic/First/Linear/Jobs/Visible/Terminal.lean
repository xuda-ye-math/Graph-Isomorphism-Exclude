module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Inputs

@[expose] public section

/-!
# The zero branch of the mixed vector solver

The semantic zero branch is a leaf. Its final type conversion must
preserve the wire representation of the coset. Under that equality the
physical gate needs no callback, and the proof of solvability of the
nonzero service is irrelevant to the execution.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Visible

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport

variable {d e k p u w v : ℕ} {j : Internal d} {R : Frame j}
    {t : Raised.Plan} {hd : 5 ≤ d}
    [Fact p.Prime] {Ω : Type} [Fintype Ω] [DecidableEq Ω]

theorem terminal (P : Plan R t e hd k) (f : R.ShortAnswers t.rules) (m : ℕ)
    (z : (extraJobs R t e hd k).Job) (code : Kind → Block)
    (V : VectorService R t e (extraJobs R t e hd k))
    (N : GI.Vector.Affine.Frame.{0,0} p Ω d) (A : Relative N u w v)
    (hn : N.Bounds (vectorSize t j)) (hr : A.roots.length ≤ (vectorSize t j)^12)
    (path : Mixed.Reached R e A.profile)
    (localMass : A.profile.mass ≤ 2 * R.maxLog)
    (hl : (family R t e hd k).label (.inr z) = A.profile.label)
    (hm : (family R t e hd k).mass (.inr z) = A.profile.mass)
    (x y : N.V) (finish : N.Raw → (extraJobs R t e hd k).Reply z)
    (sound : ∀ a, answers a = A.denote ⁻¹' {g | A.linear.act g x = y} →
      Tables.Compact (Fintype.card Ω) a → (family R t e hd k).Good (.inr z) (finish a))
    (kind : (packetAt z).kind = .vector)
    (word : (packetAt z).word = vectorWord N A j.measure x y)
    (enc : ∀ a, (packetAt z).output (finish a) = vectorReply N a)
    (hz : x = 0 ∨ y = 0) {fee : ℕ}
    (price : Jobs.Transport.gate.work (Jobs.Transport.Query.ofVector N A j.measure x y) + 5 ≤ fee) :
    Runs P f m z (guarded m code)
      (GI.Faithful.Ordinary.Frame.Enumeration.Transport.solve (.inr z) (P.recall (.inr z)) V N A hn hr path localMass hl hm x y finish sound)
      fee := by
  simp only [GI.Faithful.Ordinary.Frame.Enumeration.Transport.solve,dite_eq_left hz]
  exact ready (Jobs.Transport.Query.ofVector N A j.measure x y) kind word hz
    (enc _) rfl rfl price

end GI.Quartic.Large.Linear.Jobs.Visible
