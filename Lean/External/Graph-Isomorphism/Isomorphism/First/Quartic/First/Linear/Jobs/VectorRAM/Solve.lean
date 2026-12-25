module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Port

@[expose] public section

/-!
# Entering the common service from a nonvanishing pair

The two preliminary vector questions record their correctness with
different codomains. A successful transport is mapped back by exactly
the given finishing map. The implementation only needs the equality
of serialized answers.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

open GI.FiniteAlgebra.Transport (answers)

namespace Serves

variable {a : Invocation U} {ok : Regular.Layers.Source → Prop} (h : Serves a ok)
    {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]

include h

theorem solve {z : a.X.Job} (hz : a.reached z)
    (F : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative F u w v)
    (hn : F.Bounds (vectorSize t a.j)) (hr : A.roots.length ≤ (vectorSize t a.j)^12)
    (path : Mixed.Reached a.R e A.profile) (lm : A.profile.mass ≤ 2 * a.R.maxLog)
    (hl : (family a.R t e hd k).label (.inr z) = A.profile.label)
    (hm : (family a.R t e hd k).mass (.inr z) = A.profile.mass)
    (x y : F.V) (finish : F.Raw → a.X.Reply z)
    (sound : ∀ b, answers b = A.denote ⁻¹' {g | A.linear.act g x = y} →
      Tables.Compact (Fintype.card P) b → a.X.Good z (finish b))
    (both : ¬ (x = 0 ∨ y = 0))
    (input : (packetAt z).word = vectorWord F A a.j.measure x y)
    (output : ∀ b, (packetAt z).output (finish b) = vectorReply F b)
    (src : GI.Vector.Source.Sourced F.action (vectorSize t a.j)) :
    Visible.Displays a.P a.f z
      (GI.Faithful.Ordinary.Frame.Enumeration.Transport.solve (.inr z) (a.P.recall (.inr z))
        a.I.vector F A hn hr path lm hl hm x y finish sound) ok := by
  let pair : F.VectorPair := ⟨x,y,(not_or.mp both).1,(not_or.mp both).2⟩
  let c : VectorJob a.R t e := ⟨p,P,u,w,v,F,A,hn,hr,path,lm,pair⟩
  have valid : ∀ b, c.pair.Good b → a.X.Good z (finish b) :=
    fun b hb => sound b (hb.1.trans (A.solution x y).symm)
      (GI.Faithful.Ordinary.Frame.Enumeration.Transport.short (N := F) hb.2)
  let port : Port z := ⟨c,hl,hm,finish,valid,input,output⟩
  unfold GI.Faithful.Ordinary.Frame.Enumeration.Transport.solve
  rw [dite_eq_right both]
  exact h z hz port src

end Serves

end GI.Quartic.Large.Linear.Jobs.VectorRAM
