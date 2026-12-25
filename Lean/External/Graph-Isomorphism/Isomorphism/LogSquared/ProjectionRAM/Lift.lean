module

public import Isomorphism.LogSquared.ProjectionRAM.Fold

@[expose] public section

/-! # A charged projection from a single packed input -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Bound
open GI.LogSquaredBudget (sum power product constant)
open GI.LogSquared.Wide.Wire (Projector Projections)

structure Solver (j k : ℕ) where
  code : Program
  a : ℕ
  b : ℕ
  reply (x : One j) : x.x.t.Reply
  exact (x : One j) : x.x.t.Exact (reply x)
  run (x : One j) : Charge code k x.input (x.output (reply x))
    (LogSquaredBudget a b x.N x.x.d)

namespace Solver

variable {c : Rules} (p : Solver (c.index+6) k)

def bank (w : ℕ) : Projections c w where
  use d hd := ⟨fun n t h =>
    let z : Query w c.index := ⟨d,hd,n,t,h⟩
    (z.reply (p.reply z.fold),LogSquaredBudget p.a p.b z.fold.N z.fold.x.d)⟩
  correct d hd n t h :=
    let z : Query w c.index := ⟨d,hd,n,t,h⟩
    z.correct (p.exact z.fold)

theorem overhead (A b : ℕ) (z : Query w j) :
    A*((header z.d z.body).length+1)^b ≤
      LogSquaredBudget (0+(1+0)*b) (A+(0+2+1)*b) z.N (width z.d w) := by
  have hw : z.d + 2 ≤ LogSquaredBudget 1 0 z.N (width z.d w) := by
    rw [LogSquaredBudget.scale, pow_one, pow_zero, mul_one]
    exact (Nat.add_le_add_right (width_lower _ _) 2).trans (Scales.mk _).degree_le_P
  have hv := sum hw (z.size.trans (Exact.ordinary _ _ 2))
  rw [header,List.length_append,Codec.nat_length]
  exact product (constant A _ _) (power ((show z.d+1+z.body.length+1 ≤ z.d+2+z.body.length by
    omega).trans hv) b)

theorem install (w : ℕ) : Nonempty (Projector (p.bank w) k) := by
  have hw : Transform (fun z : Query w c.index => header z.d z.body)
      (fun z => z.fold.input) := fun e h => Query.send (y := e) h
  obtain ⟨q,A,b,hq⟩ := hw.program
  refine ⟨⟨(q k).seq p.code,0+(0+(1+0)*b)+(p.a+(0+0)*p.b),
    (1+(A+(0+2+1)*b)+1)+(0+(195+2+1)*p.b)+1,?_⟩⟩
  intro d hd N t h s hs hc
  let z : Query w c.index := ⟨d,hd,N,t,h⟩
  have hn : N^195 ≤ Monomial.eval ⟨0,195⟩ (scale (width d w)) (N+2) := by
    simpa [Monomial.eval] using Nat.pow_le_pow_left (Nat.le_add_right N 2) 195
  have hr := p.run z.fold s hs hc
  rw [← z.output] at hr
  exact ((hq k z s hs).seq hr).mono
    (sum (sum (constant 1 N (width d w)) (overhead A b z))
      (nested (u := p.a) (v := p.b) hn))

end Solver

end GI.LogSquared.ProjectionRAM
end
