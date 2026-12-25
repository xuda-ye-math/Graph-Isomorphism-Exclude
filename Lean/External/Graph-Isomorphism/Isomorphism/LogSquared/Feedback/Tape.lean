module

public import Isomorphism.LogSquared.Feedback.Compile
public import GIMachine.Driver.Growth

@[expose] public section

/-!
# Bounding the framed tape without a reply-size assumption

A RAM execution can enlarge register zero by at most its running time.
Apply this fact at every actual question, then sum over occurrences.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.CoreRAM

theorem Charge.length {p : Program} {k n : ℕ} {u v : Bits}
    (h : Charge p k u v n) : v.length ≤ u.length+n := by
  have run := h ⟨fun _ => [],fun _ => false⟩ (fun _ _ => rfl) ⟨rfl,rfl,rfl⟩
  have growth := Driver.register_length run 0
  rw [State.set_here,State.set_here] at growth
  exact growth

theorem tape_le (l : Script) (B : ℕ) (h : ∀ z ∈ l, z.2.length ≤ B) :
    (tape l).length ≤ l.length*(2*B+1) := by
  induction l with
  | nil => simp [tape]
  | cons z l ih =>
    change (Driver.frame z.2 ++ tape l).length ≤ _
    rw [List.length_append,Driver.frame_length,List.length_cons,Nat.succ_mul l.length]
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h₀ := h z (List.mem_cons_self ..)
    omega

universe u
variable {ι : Type u} {N n m : ι → ℕ} {X : ι → Deck} {k : ℕ} {child : Program}

theorem tape_bound (count : Paid N (degree X) (fun i => (X i).log.length))
    (size : Paid N (degree X) m) (priced : Paid N (degree X) n)
    (questions : ∀ i, ∀ z ∈ (X i).log, z.1.length ≤ m i)
    (children : ∀ i, (X i).children child k (n i)) :
    Paid N (degree X) (fun i => (tape (X i).log).length) := by
  let c := Paid.const N (degree X)
  have d := Paid.scale N (degree X)
  have b := ((d.add size).add priced)
  apply (count.mul (((c 2).mul b).add (c 1))).mono
  intro i
  apply tape_le
  intro z hz
  refine (children i z hz).length.trans (Nat.add_le_add_right ?_ _)
  rw [header,List.length_append,Codec.nat_length]
  exact Nat.add_le_add ((Nat.le_succ _).trans (Scales.mk _).degree_le_P) (questions i z hz)

end GI.LogSquared.Feedback
end
