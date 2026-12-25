module

public import GIMachine.WindowInput.Pair.Header
public import GIMachine.WindowInput.Pair.Discard

@[expose] public section

/-!
# A complete bit program for the product request

Four list lengths are bounded separately by the square of the degree.
The ambient lists are traversed once. The two active lists are expanded
to the square action, and the retained degree is available for projection.
-/

namespace GI.RAM.WindowInput.Pair

open Window

variable {n : ℕ} (gs rs ps : List (Table n)) (p : Table n)
  (qs : List (Table n)) (q : Table n)

def header := Program.seq (readUnary 0 25) (.seq dropList dropList)

theorem header_run (s : State) (w : Bits) (h : s.reg 0 = Codec.nat.put n ++
    ((Codec.permutation n).list.put gs ++ ((Codec.permutation n).list.put rs ++ w)))
    (h₂ : s.reg 2 = []) (h₁₅ : s.reg 15 = []) (h₂₅ : s.reg 25 = []) :
    RunsTo header s ((s.set 0 w).set 25 (ones n))
      (17*(n+1)^2*(gs.length+rs.length)+4*n+15) := by
  have hc := readUnary_exec s (show 0 ≠ 25 by decide) _ _ h
  rw [h₂₅,List.append_nil] at hc
  let tail₀ := (Codec.permutation n).list.put rs ++ w
  let u := (s.set 0 ((Codec.permutation n).list.put gs ++ tail₀)).set 25 (ones n)
  have hr := hc.within.seq ((dropList_run gs tail₀ u (by simp [u]) h₂ h₁₅).seq
    (dropList_run rs w (u.set 0 tail₀) (State.set_here ..) h₂ h₁₅))
  simp only [u,State.swap_set _ (show 25 ≠ 0 by decide),State.set_set] at hr
  refine hr.mono ?_
  ring_nf
  omega

def body := Program.seq sides finish

theorem body_run (s : State) (w : Bits)
    (h : s.reg 0 = sideBits ps p ++ (sideBits qs q ++ w))
    (hd : s.reg 25 = ones n) (he : emptySlots s) :
    RunsTo body s ((s.set 0 w).set 1 (pairedBits ps p qs q))
      (700*(n+1)^4*(ps.length+qs.length+2)) := by
  have hr := (sides_run ps p qs q s w h hd he).seq
    (finish_run ps p qs q (s.set 0 w) hd he)
  refine hr.mono ?_
  ring_nf
  omega

def packet := Codec.nat.put n ++ ((Codec.permutation n).list.put gs ++
  ((Codec.permutation n).list.put rs ++ (sideBits ps p ++ sideBits qs q)))

def build := Program.seq header body

theorem build_cost (n g r a b : ℕ) (hg : g ≤ n^2) (hr : r ≤ n^2)
    (hp : a ≤ n^2) (hq : b ≤ n^2) :
    1 + (17*(n+1)^2*(g+r)+4*n+15) + 700*(n+1)^4*(a+b+2) ≤ 1600*(n+1)^6 := by
  have h₁ := Nat.mul_le_mul_left (17*(n+1)^2) (Nat.add_le_add hg hr)
  have h₂ := Nat.mul_le_mul_left (700*(n+1)^4) (Nat.add_le_add_right (Nat.add_le_add hp hq) 2)
  refine (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_right h₁ (4*n)) 15) 1) h₂).trans ?_
  ring_nf
  omega

theorem build_run (s : State) (w : Bits) (h : s.reg 0 = packet gs rs ps p qs q ++ w)
    (he : emptySlots s) (h₂₅ : s.reg 25 = [])
    (hg : gs.length ≤ n^2) (hr : rs.length ≤ n^2)
    (hp : ps.length ≤ n^2) (hq : qs.length ≤ n^2) :
    RunsTo build s (((s.set 0 w).set 1 (pairedBits ps p qs q)).set 25 (ones n))
      (1600*(n+1)^6) := by
  simp only [packet,List.append_assoc] at h
  let u := (s.set 0 (sideBits ps p ++ (sideBits qs q ++ w))).set 25 (ones n)
  have hh := (header_run gs rs s _ h he.2.1.1 he.2.2.1 h₂₅).seq
    (body_run ps p qs q u w (by simp [u]) (by simp [u]) he)
  unfold u at hh
  rw [State.swap_set _ (show 25 ≠ 0 by decide),State.set_set,
    State.swap_set _ (show 25 ≠ 1 by decide)] at hh
  exact hh.mono (build_cost _ _ _ _ _ hg hr hp hq)

end GI.RAM.WindowInput.Pair
