module

public import GIMachine.Graph.Controller.Overlay

@[expose] public section

/-!
# Replacement of the saved partial assignment

Register 0 contains a tagged reply and register 30 the current map.
The successful branch rebuilds the map with the same length header.
The failure branch discards only the tag.
-/

namespace GI.RAM.GraphControl

open Gate GI.Graph.Greedy

variable {n : ℕ} {s : State}

def replace : Program :=
  .seq (clear 0) (.seq (clear 30)
    (.seq (transfer 12 6) (.seq (transfer 6 30) (header 30))))

def replaceFee (n : ℕ) := 14 * vectorBound n n + 13*n + 13

theorem replace_run (h₆ : s.reg 6 = []) (h₇ : s.reg 7 = ones n) (h₁₂ : s.reg 12 = [])
    (h₀ : s.reg 0 = []) (prev word body : Bits)
    (hp : prev.length ≤ vectorBound n n) (hw : word.length ≤ vectorBound n n)
    (hb : body.length ≤ vectorBound n n) :
    RunsTo replace (((s.set 30 prev).set 0 word).set 12 body)
      (s.set 30 (Codec.nat.put n ++ body)) (replaceFee n) := by
  have first := clear_exec (((s.set 30 prev).set 0 word).set 12 body) 0 word (by simp)
  rw [State.swap_set _ (show 12 ≠ 0 by decide),State.set_set,
    (s.set 30 prev).set_eq (u := []) (i := 0) (by simp [h₀])] at first
  have second := clear_exec ((s.set 30 prev).set 12 body) 30 prev (by simp)
  rw [State.swap_set _ (show 12 ≠ 30 by decide),State.set_set] at second
  let u := s.set 30 []
  have copy := transfer_exec (u.set 12 body) (show 12 ≠ 6 by decide) body rfl
  rw [State.set_set,u.set_eq (u := []) (i := 12) (by simp [u,h₁₂]),
    show (u.set 12 body).reg 6 = [] by simp [u,h₆],List.append_nil] at copy
  have back := transfer_exec (u.set 6 body.reverse) (show 6 ≠ 30 by decide) body.reverse rfl
  rw [State.set_set,u.set_eq (u := []) (i := 6) (by simp [u,h₆]),List.reverse_reverse,
    show (u.set 6 body.reverse).reg 30 = [] by simp [u],List.append_nil,List.length_reverse] at back
  unfold u at back
  rw [State.set_set] at back
  have top := header_exec (s := s.set 30 body) (dst := 30) (n := n)
    (by decide) (by simp [h₆]) (by simp [h₇])
  rw [State.set_here,State.set_set] at top
  exact (first.seq (second.seq (copy.seq (back.seq top)))).within.mono
    (by unfold replaceFee; omega)

def combine : Program := .seq (tabulate 7 2 6 emitField) replace
def combineFee (n : ℕ) := 1 + tableFee n (emitFee n) + replaceFee n

theorem combine_run (hc : Scratch s) (h₇ : s.reg 7 = ones n) (h₂ : s.reg 2 = [])
    (h₀ : s.reg 0 = []) (h₁₀ : s.reg 10 = []) (h₁₂ : s.reg 12 = [])
    (v w : Fin n → ℕ) (hv : ∀ i, v i ≤ n) (hw : ∀ i, w i ≤ n) :
    RunsTo combine ((s.set 30 ((Codec.nat.vector n).put v)).set 0 ((Codec.nat.vector n).put w))
      (s.set 30 ((Codec.nat.vector n).put (overlay v w))) (combineFee n) := by
  let u := (s.set 30 ((Codec.nat.vector n).put v)).set 0 ((Codec.nat.vector n).put w)
  have hu : Scratch u := (hc.set (i := 30) (by unfold external; decide) _).set
    (i := 0) (by unfold external; decide) _
  have write := emitField_run hu (by simp [u,h₁₀]) v w hv hw (by simp [u]) rfl
  have tab := tabulate_run write (count := 7) (by simp [u,h₇]) (by simp [u,h₂]) hu.spare
    (by decide) (by decide) (by decide) (by decide)
  rw [show u.reg 12 = [] by simp [u,h₁₂],List.append_nil] at tab
  let body := (List.ofFn fun i => Codec.nat.put (overlay v w i)).flatten
  have eq : (Codec.nat.vector n).put (overlay v w) = Codec.nat.put n ++ body := by
    change Codec.nat.put (List.ofFn (overlay v w)).length ++
      (List.ofFn (overlay v w)).flatMap Codec.nat.put = _
    rw [List.length_ofFn,List.flatMap_def,List.map_ofFn]
    rfl
  have hb := vector_bound _ (overlay_bound v w hv hw)
  rw [eq,List.length_append] at hb
  rw [eq]
  exact tab.seq (replace_run hc.spare h₇ h₁₂ h₀ _ _ body (vector_bound v hv) (vector_bound w hw)
    (by omega))

def commit : Program :=
  .branch (.top 0) (.seq (.op (.pop 0)) combine) (.op (.pop 0))

def commitFee (n : ℕ) := 3 + combineFee n

theorem commit_no (h₀ : s.reg 0 = []) :
    Executes commit (s.set 0 [false]) s 2 := by
  have pop : Executes (.op (.pop 0)) (s.set 0 [false]) s 1 := by
    simpa [Op.apply,Op.cost,s.set_eq h₀] using Executes.op (s.set 0 [false]) (.pop 0)
  exact Executes.choose_no (by simp [Test.eval]) pop

theorem commit_yes (hc : Scratch s) (h₇ : s.reg 7 = ones n) (h₂ : s.reg 2 = [])
    (h₀ : s.reg 0 = []) (h₁₀ : s.reg 10 = []) (h₁₂ : s.reg 12 = [])
    (v w : Fin n → ℕ) (hv : ∀ i, v i ≤ n) (hw : ∀ i, w i ≤ n) :
    RunsTo commit ((s.set 30 ((Codec.nat.vector n).put v)).set 0
      (true :: (Codec.nat.vector n).put w))
      (s.set 30 ((Codec.nat.vector n).put (overlay v w))) (commitFee n) := by
  have pop (t : State) (word : Bits) :
      Executes (.op (.pop 0)) (t.set 0 (true :: word)) (t.set 0 word) 1 := by
    simpa [Op.apply,Op.cost] using Executes.op (t.set 0 (true :: word)) (.pop 0)
  have use := combine_run hc h₇ h₂ h₀ h₁₀ h₁₂ v w hv hw
  unfold commit
  rw [commitFee,show 3 + combineFee n = 1+(1+1+combineFee n) by omega]
  exact RunsTo.choose_yes (by simp [Test.eval]) ((pop _ _).within.seq use)

end GI.RAM.GraphControl
