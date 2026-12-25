module

public import Isomorphism.First.Caller.Wreath.Match
public import Isomorphism.First.Caller.Wreath.Realization

@[expose] public section

/-!
# Two machine branches of a short alignment
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Short

open GI.Tables GI.RAM

def branch (p : Program) (b : Block) :=
  Block.seq (.basic p) (.branch (.top 0) (.seq (.basic (.op (.pop 0))) b) (.basic .skip))

variable {Q : Type*} {port : Q → State → State → Prop}
    {x y : State} {p : Program} {b : Block} {N M : ℕ} {l : List Q}

theorem miss (run : RunsTo p x (x.set 0 [false]) N) :
    ∃ n, Block.Eval port (branch p b) x (x.set 0 [false]) n [] ∧ n ≤ N + M + 4 := by
  obtain ⟨u,h,hb⟩ := run
  exact ⟨_,.seq (.basic h) (.branch (.basic (Executes.skip _))),by omega⟩

theorem hit {w : Bits} (run : RunsTo p x (x.set 0 (true :: w)) N)
    (send : ∃ m, Block.Eval port b (x.set 0 w) y m l ∧ m ≤ M) :
    ∃ n, Block.Eval port (branch p b) x y n l ∧ n ≤ N + M + 4 := by
  obtain ⟨u,h,hb⟩ := run
  obtain ⟨v,e,eb⟩ := send
  have pop : Executes (.op (.pop 0)) (x.set 0 (true :: w)) (x.set 0 w) 1 := by
    simpa [Op.apply,Op.cost] using Executes.op (x.set 0 (true :: w)) (.pop 0)
  exact ⟨_,.seq (.basic h) (.branch (.seq (.basic pop) e)),by omega⟩

theorem estimate (a b c e u v : ℕ) (hv : 2 ≤ v) :
    a*(u+2)^b + c*v^e + 4 ≤ (a+c+4)*(v+u)^(max b e) := by
  have ha : a*(u+2)^b ≤ a*(v+u)^(max b e) :=
    Orbits.scale (by omega) (by omega) (le_max_left _ _)
  have hc : c*v^e ≤ c*(v+u)^(max b e) :=
    Orbits.scale (by omega) (by omega) (le_max_right _ _)
  have he : 1 ≤ (v+u)^(max b e) := Nat.one_le_pow _ _ (by omega)
  rw [Nat.add_mul,Nat.add_mul]
  omega

variable {deg k d : ℕ} {r : Rates} {w : Payload} {h : GammaHat d w.baseGroup}
    {hf : w.FaithfulFirst} {n m : ℕ} {ρ : RightAction w.baseGroup (Fin n)}
    {σ : RightAction w.baseGroup (Fin m)}

theorem select (P : Layers.Match (deg+12)) (S : Layers.Send deg k r)
    (f : w.FirstReplies h hf r) (valid : ∀ q : w.FirstTask h hf r, q.val.Good w.p (f q))
    (p : Layer ρ σ) (a : Fin m) (c : Cells w.baseGroup n) (u : w.baseGroup)
    (hd : (p.children a).points.length ≤ d) (hc : ∀ i j, Compact w.p ((p.grid a c u).cell i j))
    (hs : (localPort (deg+12)).prepared d x)
    (hw : x.reg 0 = alignedRaw (w.firstBase h hf) p a c u) :
    let D := p.align (w.firstBase h hf) a c u r (w.firstTable h hf) hd
    ∃ t, Block.Eval (Resolve.rawPort k w h hf f) (branch P.program S.code) x
      (x.set 0 (Orbits.wire w h hf (D.run f))) t (D.requests f) ∧
      t ≤ P.A * ((alignedRaw (w.firstBase h hf) p a c u).length+2)^P.b +
        S.A * (Orbits.cost w h hf f D)^S.b + 4 := by
  have run := P.run (w.firstBase h hf) p a c u x (fun i hi => hs.1 i (.inr hi))
  rw [x.set_eq hw,← Match.output,First.Blocks.Greedy.result_eq] at run
  dsimp only
  rw [Layer.align]
  split
  · rename_i eq
    erw [eq] at run
    exact miss run
  · rename_i π eq
    let z := (p.grid a c u).success eq
    have send := S.run d w h hf f valid p a c u hd z hc
      (x.set 0 (alignedWord w h hf p a c u z)) (Send.slot hs _) rfl
    rw [State.set_set] at send
    erw [eq] at run
    exact hit (w := alignedWord w h hf p a c u z) run send

end GI.Graph.FirstPlans.Frame.Layers.Short
