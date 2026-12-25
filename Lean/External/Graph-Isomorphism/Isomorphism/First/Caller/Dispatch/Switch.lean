module

public import Isomorphism.First.Caller.Dispatch.Search
public import Isomorphism.First.Caller.Dispatch.Dialogue

@[expose] public section

/-!
# Selecting the short or long computation on the actual arity

A test on the first two fields and the recorded degree takes place
before cap generation. Short blocks therefore never incur a long
image-search charge.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Split

open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Cap GI.Tables

variable {deg k a d n m : ℕ} {r : Rates} {M : Orbits.Services r a}
    (J : Short deg k r) (L : Long deg k M)

def program (deg : ℕ) (short long : Block) :=
  Block.seq (.basic (Host.probe deg).program) (select short long)

def factor := 4 + (Host.probe deg).A + J.A + L.A

def exponent := max (Host.probe deg).b (max J.b L.b)

variable (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (f : w.FirstReplies h hf r) (hv : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    {ρ : RightAction w.baseGroup (Fin n)} {σ : RightAction w.baseGroup (Fin m)}
    (p : Layer ρ σ) (i : Fin m) (c : Cells w.baseGroup n) (u : w.baseGroup)
    (hn : n ≤ (w.firstTable h hf).rows) (hp : (p.children i).action.Primitive)
    (hc : Compatible ρ (entries c)) (hs : SmallCells w.p c)

include hv hc hs in
theorem switch_run (s : State) (hr : ready deg w h hf s)
    (hw : s.reg 0 = alignedRaw (w.firstBase h hf) p i c u) :
    let R := w.firstBase h hf
    let t := w.firstTable h hf
    let D := continuation R t ((by decide : 1 ≤ 5).trans hd) p i c u hn hp (M d hd)
    let N := Orbits.cost w h hf f D + (alignedRaw R p i c u).length + allowance R t p i a
    LocalRun (Resolve.rawPort k w h hf f) (program deg J.code L.code) s
      (s.set 0 (Orbits.wire w h hf (D.run f))) (D.requests f) (factor J L * N^exponent J L) := by
  intro R t D N
  let raw := alignedRaw R p i c u
  have hN : 0 < N := by unfold N Orbits.cost; omega
  have hu : (host w h hf p i c u).width+1 ≤ N := by
    rw [host_width]
    unfold N Orbits.cost R
    omega
  have ht := ((Host.probe deg).run _ _ (host_ready w h hf p i c u s hr hw)).mono
    (scale hu hN (show (Host.probe deg).b ≤ exponent J L from le_max_left _ _))
  change RunsTo _ s (s.set 0 (decide ((p.children i).points.length ≤ d) :: raw)) _ at ht
  have hpos : 0 < N^exponent J L := Nat.pow_pos hN
  by_cases hl : (p.children i).points.length ≤ d
  · rw [decide_eq_true hl] at ht
    have eq : D = p.align R i c u r t hl := by unfold D continuation; rw [dite_eq_left hl]
    have bound : Orbits.cost w h hf f (p.align R i c u r t hl) + raw.length ≤ N := by
      unfold N
      rw [eq]
      exact Nat.le_add_right _ _
    have hb := J.run d w h hf f hv p i c u hl (fun _ _ => hs _ _) _
      (hr.set raw).1 (State.set_here ..)
    rw [State.set_set] at hb
    have hy := (show LocalRun _ _ _ _ _ _ from hb).mono
      (scale bound hN (show J.b ≤ exponent J L by unfold exponent; omega))
    have hz := LocalRun.after ht (select_yes L.code hy)
    rw [eq]
    refine hz.mono ?_
    simp only [factor,Nat.add_mul]
    omega
  · rw [decide_eq_false hl] at ht
    have eq : D = p.dispatch R i c u t ((by decide : 1 ≤ 5).trans hd) hn hp hl (M d hd) := by
      unfold D continuation
      rw [dite_eq_right hl]
    have bound : longCost a w h hf f
        (p.dispatch R i c u t ((by decide : 1 ≤ 5).trans hd) hn hp hl (M d hd)) raw ≤ N := by
      unfold N allowance
      rw [eq,ite_eq_right hl]
      exact le_rfl
    have hb := L.run d hd w h hf f hv p i c u hn hp hl hc hs _ (hr.set raw) (State.set_here ..)
    rw [State.set_set] at hb
    have hy := hb.mono (scale bound hN (show L.b ≤ exponent J L by unfold exponent; omega))
    have hz := LocalRun.after ht (select_no J.code hy)
    rw [eq]
    refine hz.mono ?_
    simp only [factor,Nat.add_mul]
    omega

end GI.Graph.FirstPlans.Frame.Layers.Split
