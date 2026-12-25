module

public import Isomorphism.First.Caller.Frame
public import GIMachine.First.Header.Save
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

/-!
# The residual first-table kernel

Only a table packet and the degree are required. The block returns a
list of faithful-coordinate permutations. All other caller data,
including register 29, must survive the dialogue unchanged.
-/

namespace GI.Graph.FirstPlans.Frame

open GI.RAM GI.Tables

def localPort (deg : ℕ) : Interface where
  slot := 0
  degree := 26
  different := by decide
  ready s := ∀ i, (1 ≤ i ∧ i ≤ 28 ∧ i ≠ 26) ∨ 30+deg ≤ i → s.reg i = []

theorem local_ready {deg k d : ℕ} (hk : deg+1 ≤ k) {s : State}
    (hs : (localPort deg).prepared d s) : (Alternative.Direct.inner k).prepared d s :=
  ⟨⟨hs.1 27 (.inl (by decide)),fun i hi => hs.1 i (by omega)⟩,hs.2⟩

theorem hold_ready {deg d : ℕ} {s : State} (hs : (outer deg).prepared d s)
    (u v : Bits) : (localPort deg).prepared d ((s.set 0 u).set 29 v) := by
  refine ⟨fun i hi => ?_,?_⟩
  · rw [State.set_other _ (show i ≠ 29 by omega),State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1 i (by omega)
  · exact hs.2

structure Kernel (deg k : ℕ) {r : Rates} (T : ∀ d, 5 ≤ d → Reduction r d) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
      (g : Answers d), Valid g →
    let D := w.firstPlan h hf (T d hd)
    let bits := ((w.firstTable h hf).packet (w.firstBase h hf)).encode
    ∃ ys : List (Window.Table w.p), ys.Perm ((w.ambient (D.run g)).map Prod.fst) ∧
      ∀ s, (localPort deg).prepared d s → s.reg 0 = bits →
        ∃ n, Block.Eval (port (Alternative.Direct.inner k) g) code s
          (s.set 0 ((Codec.permutation w.p).list.put ys)) n (D.requests g) ∧
          n ≤ A * (bits.length + 2 + d + D.localCost g)^b

theorem reorder {α β : Type} (f : α → β) {xs : List α} {ys : List β}
    (h : ys.Perm (xs.map f)) : ∃ zs : List α, ys = zs.map f ∧ zs.Perm xs := by
  change Relation.Comp (fun ys zs => ys = List.map f zs) List.Perm ys xs
  rw [List.eq_map_comp_perm]
  exact h

end GI.Graph.FirstPlans.Frame
