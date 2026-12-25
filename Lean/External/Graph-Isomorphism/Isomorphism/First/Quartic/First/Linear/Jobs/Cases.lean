module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Run

@[expose] public section

/-!
# Six mathematical branches behind the three physical tags

Comparison and probe reduce to vector transport. The two charts share
a tag. The direct recursive vector and attachment cases do not need a
new dispatch inside the mathematical service.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

open GI.RAM GI.Quartic.OrdinaryRAM
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

abbrev First (R : Frame j) (t : Raised.Plan) (hd : 5 ≤ d) (k : ℕ) :=
  GI.Faithful.Ordinary.Frame.Enumeration.Linear R t hd k

abbrev atFirst (L : First R t hd k) (w : Question L.equation) (h : L.reached (e := e) w) :
    (extraJobs R t e hd k).Job := .inl (.inl (L.child w h))

variable (I : Inputs R t e hd k (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e)) (P : Plan R t e hd k)
    (f : R.ShortAnswers t.rules) (m : ℕ) (code : Kind → Block)

structure Cases (ready : (extraJobs R t e hd k).Job → Prop) (fee : ℕ) : Prop where
  compare : ∀ (L : First R t hd k) (a : L.Label) (x y : L.Vector a)
      (h : L.reached (e := e) (.compare a x y)),
    let z := atFirst L (.compare a x y) h
    ready z → Runs P f m z code
      (L.comparison _ I.vector a x y h (P.recall (.inr z))) fee
  probe : ∀ (L : First R t hd k) (a : L.Label) (h : L.reached (e := e) (.probe a)),
    let z := atFirst L (.probe a) h
    ready z → Runs P f m z code (L.probe _ I.vector a h (P.recall (.inr z))) fee
  preliminary : ∀ (L : First R t hd k) (b : L.Saved) (y : L.Chart) (hy : L.fits y)
      (h : L.reached (e := e) (.preliminary b y hy)),
    let z := atFirst L (.preliminary b y hy) h
    ready z → Runs P f m z code
      (L.chart _ (I.principal L) b y hy h (P.recall (.inr z))) fee
  orbit : ∀ a : Orbit.Job R t e hd k,
    let z : (extraJobs R t e hd k).Job := .inl (.inr a)
    ready z → Runs P f m z code (Orbit.route _ a (I.orbit a) (P.recall (.inr z))) fee
  vector : ∀ a : GI.Faithful.Ordinary.Frame.Quartic.Child R t e,
    let z : (extraJobs R t e hd k).Job := .inr (.inl a)
    ready z → Runs P f m z code (I.run z (P.recall (.inr z))) fee
  attachment : ∀ a : GI.Faithful.Ordinary.Frame.Quartic.FullAttachment R t e,
    let z : (extraJobs R t e hd k).Job := .inr (.inr a)
    ready z → Runs P f m z code (I.attachment a (P.recall (.inr z))) fee

variable {I P f m code}

theorem Cases.all {ready : (extraJobs R t e hd k).Job → Prop} {fee : ℕ}
    (h : Cases I P f m code ready fee) (z : (extraJobs R t e hd k).Job) (hz : ready z) :
    Runs P f m z code (I.run z (P.recall (.inr z))) fee := by
  rcases z with (⟨⟨u,F,he,scope,x,hx,w⟩,path⟩|a)|(a|a)
  · let L : First R t hd k := ⟨u,F,he,scope,x,hx⟩
    cases w with
    | compare a s t => exact h.compare L a s t path hz
    | probe a => exact h.probe L a path hz
    | preliminary b y hy => exact h.preliminary L b y hy path hz
  · exact h.orbit a hz
  · exact h.vector a hz
  · exact h.attachment a hz

end GI.Quartic.Large.Linear.Jobs
