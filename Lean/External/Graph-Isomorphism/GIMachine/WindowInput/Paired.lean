module

public import GIMachine.WindowInput.Pair.Visible

@[expose] public section

/-!
# Constructing the window request by one fixed bit program

The input is the numbered faithful intersection payload. The program
writes the entire square packet, retains the original degree for the
projection, and leaves all other working registers empty.
-/

namespace GI.RAM.WindowInput

open GI.Faithful GI.Faithful.Window

def paired := Pair.build

theorem paired_cost {d : ℕ} (x : Input d) (w : Bits) (s : State)
    (h : s.reg 0 = x.payload.encode ++ w) (he : ∀ i, 1 ≤ i → i ≤ 25 → s.reg i = []) :
    RunsTo paired s (((s.set 0 w).set 1 (task x).encode).set 25 (ones x.degree))
      (1600*(x.degree+1)^6) := by
  have hs : Pair.emptySlots s := by
    unfold Pair.emptySlots emptyTable emptyDigits emptySearch
    repeat' first | exact he _ (by decide) (by decide) | constructor
  rw [Pair.original] at h
  rw [Pair.projected]
  obtain ⟨hg,hr,hp,hq⟩ := x.compact
  exact Pair.build_run _ _ _ _ _ _ s w h hs (he 25 (by decide) le_rfl)
    (by simpa only [Pair.visible,List.length_map] using hg)
    (by simpa only [Pair.visible,List.length_map] using hr)
    (by simpa only [Pair.visible,List.length_map] using hp)
    (by simpa only [Pair.visible,List.length_map] using hq)

theorem paired_run {d : ℕ} (x : Input d) (s : State)
    (h : s.reg 0 = x.payload.encode) (he : ∀ i, 1 ≤ i → i ≤ 25 → s.reg i = []) :
    RunsTo paired s (((s.set 0 []).set 1 (task x).encode).set 25 (ones x.degree))
      ((task x).size^10) :=
  (paired_cost x [] s (by simpa only [List.append_nil] using h) he).mono (Pair.size_cost x)

end GI.RAM.WindowInput
