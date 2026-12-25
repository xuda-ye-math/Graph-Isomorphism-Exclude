module

public import Isomorphism.First.Alternative.Promotion.Split

@[expose] public section

/-!
# Joining the enlarged base with the original cover

The block-major list precedes the original generators. Saved base
generators are available for their own independent compression.
-/

namespace GI.RAM.FrameTable.Promotion

variable {n : ℕ} (ps gs : List (Window.Table n))

def addCounts := Program.seq (readUnary 0 2) (readUnary 22 2)

theorem addCounts_run (s : State) (h₂ : s.reg 2 = []) :
    RunsTo addCounts ((s.set 22 (list gs)).set 0 (list ps))
      (((s.set 22 (source gs)).set 2 (ones (ps++gs).length)).set 0 (source ps))
      (4*(ps++gs).length + 7) := by
  have hp := readUnary_exec ((s.set 22 (list gs)).set 0 (list ps)) (show 0 ≠ 2 by decide)
    ps.length (source ps) rfl
  rw [State.set_set,show ((s.set 22 (list gs)).set 0 (list ps)).reg 2 = [] from h₂,
    List.append_nil,State.swap_set _ (show 0 ≠ 2 by decide)] at hp
  have hg := readUnary_exec (((s.set 22 (list gs)).set 2 (ones ps.length)).set 0 (source ps))
    (show 22 ≠ 2 by decide) gs.length (source gs) rfl
  rw [State.set_other _ (show 2 ≠ 0 by decide), State.set_here,← ones_add,
    Nat.add_comm gs.length,← List.length_append,State.swap_set _ (show 0 ≠ 22 by decide),
    State.swap_set _ (show 2 ≠ 22 by decide),State.set_set,
    State.swap_set _ (show 0 ≠ 2 by decide),State.set_set] at hg
  apply (hp.seq hg).within.mono
  rw [List.length_append]
  omega

def attach := Program.seq (move 0 22) (.seq (prependUnary 2 22) (move 22 0))

theorem attach_run (s : State) (hs : Free s) (h₂₂ : s.reg 22 = []) :
    RunsTo attach (((s.set 22 (source gs)).set 2 (ones (ps++gs).length)).set 0 (source ps))
      (s.set 0 (list (ps++gs)))
      (10*(source ps).length + 5*(ps++gs).length + 10*(list (ps++gs)).length + 11) := by
  let t := (s.set 22 (source gs)).set 2 (ones (ps++gs).length)
  have hm := move_to t (show 0 ≠ 22 by decide) (by decide) (by decide) (source ps)
    (hs 0 (by decide)) (hs 19 (by decide))
  rw [show t.reg 22 = source gs from rfl,show source ps ++ source gs = source (ps++gs)
    from List.flatMap_append.symm] at hm
  unfold t at hm
  rw [State.swap_set _ (show 2 ≠ 22 by decide),State.set_set] at hm
  let u := (s.set 22 (source (ps++gs))).set 2 (ones (ps++gs).length)
  have hc := prependUnary_exec u (show 2 ≠ 22 by decide) (ps++gs).length rfl
  rw [show u.reg 22 = source (ps++gs) from rfl] at hc
  unfold u at hc
  rw [State.set_set,State.set_eq _ (show (s.set 22 (source (ps++gs))).reg 2 = []
    from hs 2 (by decide)),State.set_set] at hc
  have hf := move_empty s (show 22 ≠ 0 by decide) (by decide) (by decide)
    (list (ps++gs)) h₂₂ (hs 0 (by decide)) (hs 19 (by decide))
  apply (hm.within.seq (hc.within.seq hf)).mono
  omega

def join := Program.seq addCounts attach

theorem join_run (s : State) (hs : Free s) (h₂₂ : s.reg 22 = [])
    (hp : (ps++gs).length ≤ n^3+n^2) :
    RunsTo join ((s.set 22 (list gs)).set 0 (list ps)) (s.set 0 (list (ps++gs)))
      (48*width n) := by
  have hm := addCounts_run ps gs s (hs 2 (by decide))
  have ht := attach_run ps gs s hs h₂₂
  apply (hm.seq ht).mono
  have hw := raw_size (ps++gs) hp
  have hv : (ps++gs).length + 1 + ((source ps).length + (source gs).length) =
      (list (ps++gs)).length := by
    change _ = (Codec.nat.put (ps++gs).length ++ source (ps++gs)).length
    simp only [List.length_append,Codec.nat_length,source,List.flatMap_append]
  omega

def duplicate := Program.seq (copy 0 21 4) join

theorem duplicate_run (s : State) (hs : Free s) (h₂₁ : s.reg 21 = []) (h₂₂ : s.reg 22 = [])
    (hp : (ps++gs).length ≤ n^3+n^2) :
    RunsTo duplicate ((s.set 22 (list gs)).set 0 (list ps))
      ((s.set 21 (list ps)).set 0 (list (ps++gs))) (65*width n) := by
  let t := (s.set 22 (list gs)).set 0 (list ps)
  have hc := copy_exec t (show 0 ≠ 21 by decide) (show 0 ≠ 4 by decide) (by decide)
    (hs 4 (by decide))
  rw [show t.reg 0 = list ps from rfl,show t.reg 21 = [] from h₂₁,List.append_nil] at hc
  unfold t at hc
  rw [State.swap_set _ (show 0 ≠ 21 by decide),State.swap_set _ (show 22 ≠ 21 by decide)] at hc
  have hm := join_run ps gs _ (hs.set (i := 21) (by decide) (list ps)) h₂₂ hp
  have hw := raw_size ps (by rw [List.length_append] at hp; omega)
  have hn := width_ge (n := n)
  exact (hc.within.seq hm).mono (by omega)

end GI.RAM.FrameTable.Promotion
