module

public import Isomorphism.SingleExponential.Projection.Walk.Read
public import Isomorphism.First.Quartic.Projection.Wide.Return
public import GIMachine.First.Quartic.Projection.Inflation.Walk.Engine

@[expose] public section

/-!
# Final projection and erasure of the saved input

The paired answer and the original packet suffice to compute the
compressed first coordinate. The queue is empty at this point.
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Walk

open GI.Faithful Formula ShortRead.Second

open GI.RAM.QuarticProjection.Inflation.Walk (active saved scratch queue hold available reply_set empty)

structure Final where
  d : ℕ
  N : ℕ
  t : TopQuestion d
  r : t.Pairs

def ports : Context Final :=
  ⟨Bool,fun b f => if b then capped f.N f.t else Cyclic.pairs f.t f.r⟩

theorem finish_word : Word ports (fun f => answer f.t (f.t.finishPairs f.r)) := by
  have h := (parse_capped (d := Final.d) (N := Final.N) (t := Final.t)
    (Word.input ports true)).2
  have p := (parse_project (d := Final.d) (N := Final.N) (t := Final.t) h).2
  exact Cyclic.finish (t := Final.t) Final.r (Cyclic.points_num (t := Final.t) p)
    (Word.input ports false)

structure Closing (k : ℕ) where
  code : Program
  cost : ℕ → ℕ
  poly : Poly cost
  run : ∀ {d : ℕ} (N : ℕ) (t : TopQuestion d) (r : t.Pairs) (s : State) (n : ℕ),
    Clean k s → (capped N t).length ≤ n → (Cyclic.pairs t r).length ≤ n →
    RunsTo code (active k s (capped N t) [] (Cyclic.pairs t r))
      (s.set 0 (answer t (t.finishPairs r))) (cost n)

theorem closing (k : ℕ) : Nonempty (Closing k) := by
  let addr := fun b : Bool => if b then saved k else 0
  obtain ⟨p,c,hc,run⟩ := finish_word.assign addr (dst := 0) (base := scratch k)
    (by rintro (_|_) <;> simp [addr,saved,scratch]) (by unfold scratch; omega)
  refine ⟨⟨.seq p (clear (saved k)),_,((Poly.const 1).add hc).add
    (((Poly.const 2).mul Poly.input).add (Poly.const 1)),?_⟩⟩
  intro d N t r s n hs hx hz
  let x := capped N t
  let z := Cyclic.pairs t r
  have h := run (active k s x [] z) ⟨d,N,t,r⟩ n
    (by
      rintro (_|_)
      · exact State.set_here ..
      · exact hold ..)
    (by
      rintro (_|_)
      · exact hz
      · exact hx) hz (available (fun i hi => hs i (.inr (by unfold scratch at hi; omega))) _ _ _)
  rw [reply_set] at h
  have he : s.reg (queue k) = [] := hs _ (.inr (by unfold queue; omega))
  simp only [empty he] at h ⊢
  exact h.seq ((Wide.erase k s x _ hs).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hx) _))

end GI.RAM.QuarticProjection.SingleExponential.Inflation.Walk
