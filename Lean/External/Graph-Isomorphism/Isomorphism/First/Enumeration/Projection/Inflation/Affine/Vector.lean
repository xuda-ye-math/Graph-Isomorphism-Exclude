module

public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Vector
public import GIReduce.Bound.Enumeration.Inflation.Projection
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.Enumeration.Affine.Descent.Routine
public import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Bounds
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Leaf

@[expose] public section

/-!
# Calling the affine solver and translating back into the paired coset
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Affine

open GI.Faithful GI.Faithful.Layer GI.Vector.Affine GI.Enumeration.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open Formula First ShortRead GI.RAM.Quartic.Aligned.Common
open GI.RAM.First.Quartic.Inflation.Affine.Descent (EnumerationSolver)
open GI.RAM.First.Quartic.Inflation.Solvable (shift)

attribute [local instance] Call.v

variable {i k r : ℕ} (D : ∀ d, Procedures d i) (ha : ∀ d, (D d).solver.Priced r)

namespace Valid

variable (z : Valid i)

def enumerationCap := capacity z.d i z.N

theorem enumerationCall (h : EnumerationSolver (k+1) i D) :
    Linear.Flow k (fun x : Valid i => x.d) enumerationCap prepared (restored D) := by
  have call : Linear.Flow (k+1) (fun x : Valid i => x.d) enumerationCap (fun x => x.problem.input)
      (fun x => x.problem.output D x.fits) := by
    refine ⟨h.code,_,(Poly.const h.C).mul (Walk.pow_poly h.b),?_⟩
    intro x n hn _ s hd hs
    exact (h.run x.problem x.fits s hd hs).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
  exact call.framed saved

theorem enumerationFlow (h : EnumerationSolver (k+1) i D) :
    Linear.Flow k (fun x : Valid i => x.d) enumerationCap input (output D ha) :=
  (Linear.Flow.word prepare).seq ((enumerationCall D h).seq (Linear.Flow.word (translate D ha)))

theorem enumerationPriced (h : EnumerationSolver (k+1) i D) :
    ∃ (code : Program) (C b : ℕ), ∀ (x : Valid i) (s : State),
      s.reg 26 = Codec.nat.put x.d → Clean k s →
      RunsTo code (s.set 0 x.input) (s.set 0 (x.output D ha)) (C * x.enumerationCap ^ b) := by
  obtain ⟨code,f,hf,run⟩ := enumerationFlow D ha h
  obtain ⟨C,b,hb⟩ := Walk.priced (hf.comp (Walk.pow_poly 10))
  refine ⟨code,C,b,?_⟩
  intro x s hd hs
  have hp : 1 ≤ x.enumerationCap := (by decide : 1 ≤ 16).trans
    (enough (d := x.d) i (x.t.min_measure.trans x.h.1.1.1.1))
  have hw := request_bound_enumeration x.hd x.h x.B x.U x.j x.a x.hl
  exact (run x (x.enumerationCap^10) (Nat.le_self_pow (by decide) _) hw s hd hs).mono (hb x.enumerationCap hp)

end Valid

def enumerationVector (h : EnumerationSolver (k+1) i D) :
    Linear.EnumerationVectorLeaf k i (fun d => (D d).solver) ha := Classical.choice (by
  obtain ⟨code,C,b,run⟩ := Valid.enumerationPriced D ha h
  refine ⟨code,C,b,?_⟩
  intro d hd N t h he B U hb v _ _ j a e hl s hs hc
  let x : Valid i := ⟨⟨d,N,t,B,U,hb,v,j,a,e⟩,hd,h,he,hl⟩
  exact run x s hs hc)

end GI.RAM.QuarticProjection.Inflation.Affine
