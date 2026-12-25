module

public import Isomorphism.SingleExponential.Projection.Affine.Solver
public import Isomorphism.SingleExponential.Projection.Linear.Program
public import GIMachine.First.Labels.Transform
public import GIMachine.First.Quartic.Projection.Inflation.Walk.Engine

@[expose] public section

/-!
# Calling the affine solver and translating back into the paired coset

The representative and the degree survive the call in one private
register. Only the recovered representative is multiplied by the saved
permutation. The returned subgroup generators keep their original order.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine

open GI.Faithful GI.Faithful.Layer GI.Vector.Affine GI.SingleExponential.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open Formula First ShortRead GI.RAM.Quartic.Aligned.Common
open GI.RAM.QuarticProjection.Inflation.Linear (Flow)
open GI.RAM.First.Quartic.Inflation.Solvable (shift)

attribute [local instance] Call.v

variable {i k : ℕ} (A : ∀ d, Inflated.AffineSolver d i)

namespace Valid

variable (z : Valid i)

def input := z.request

def saved := Codec.nat.put (z.t.points + z.t.points) ++ z.toCall.saved

def prepared := Driver.frame z.saved ++ z.problem.input

def restored := Driver.frame z.saved ++ response A z.problem z.fits

def output := Pullback.reply (Wreath.square z.t.faithful)
  (GI.SingleExponential.Inflation.leaves z.t z.h z.he z.B z.U z.hb (v := z.v)
    (A z.d) z.j z.a z.e z.hl).data.answer

def cap := capacity z.d i z.N

theorem prepare : Word (Restrict.single (input (i := i))) prepared := by
  let v : ∀ x : Valid i, x.B.VectorLayer x.U := fun x => x.v
  have h := Linear.request_read (d := fun x : Valid i => x.d)
    (N := fun x => x.N) (t := fun x => x.t) (B := fun x => x.B)
    (U := fun x => x.U) (j := fun x => x.j) (a := fun x => x.a)
    (Restrict.input input)
  obtain ⟨hg,hr⟩ := h.parts
  have hw := (chart h).input_word (fun x => x.hb) (fun x => x.e) hg hr
  have hm := (chart h).toSlot.points
  exact (Fields.frame_word ((hm.add hm).put.append hr)).append (h.size.put.append hw)

set_option maxHeartbeats 600000 in
theorem translate : Word (Restrict.single (restored A)) (output A) := by
  have h := Restrict.input (restored A)
  unfold restored at h
  obtain ⟨s,p⟩ := Fields.split h
  unfold saved at s
  obtain ⟨hn,hr⟩ := Labels.readNat s
  exact shift (fun x : Valid i => Wreath.square x.t.faithful)
    (fun x => (listGroup x.a.generators).subtype)
    (fun x => x.a.rep)
    (fun x => ((A x.d).run x.N x.x x.fits).1.answer) hn hr p

theorem call (h : Solver (k+1) i A) :
    Flow k (fun x : Valid i => x.d) cap prepared (restored A) := by
  have call : Flow (k+1) (fun x : Valid i => x.d) cap (fun x => x.problem.input)
      (fun x => response A x.problem x.fits) := by
    refine ⟨h.code,_,(Poly.const h.C).mul (GI.RAM.QuarticProjection.Inflation.Walk.pow_poly h.b),?_⟩
    intro x n hn _ s hd hs
    exact (h.run x.problem x.fits s hd hs).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
  exact call.framed saved

theorem flow (h : Solver (k+1) i A) :
    Flow k (fun x : Valid i => x.d) cap input (output A) :=
  (Flow.word prepare).seq ((call A h).seq (Flow.word (translate A)))

theorem priced (h : Solver (k+1) i A) :
    ∃ (code : Program) (C b : ℕ), ∀ (x : Valid i) (s : State),
      s.reg 26 = Codec.nat.put x.d → Clean k s →
      RunsTo code (s.set 0 x.input) (s.set 0 (x.output A)) (C * x.cap ^ b) := by
  obtain ⟨code,f,hf,run⟩ := flow A h
  obtain ⟨C,b,hb⟩ := GI.RAM.QuarticProjection.Inflation.Walk.priced (hf.comp (GI.RAM.QuarticProjection.Inflation.Walk.pow_poly 10))
  refine ⟨code,C,b,?_⟩
  intro x s hd hs
  have hp : 1 ≤ x.cap := (by decide : 1 ≤ 16).trans
    (enough (d := x.d) i (x.t.min_measure.trans x.h.1))
  have hw := request_bound x.h x.B x.U x.j x.a x.hl
  exact (run x (x.cap^10) (Nat.le_self_pow (by decide) _) hw s hd hs).mono (hb x.cap hp)

end Valid

def vector (h : Solver (k+1) i A) :
    Linear.VectorLeaf k i A := Classical.choice (by
  obtain ⟨code,C,b,run⟩ := Valid.priced A h
  refine ⟨code,C,b,?_⟩
  intro d hd N t h he B U hb v j a e hl s hs hc
  let x : Valid i := ⟨⟨d,N,t,B,U,hb,v,j,a,e⟩,hd,h,he,hl⟩
  exact run x s hs hc)

end GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine
