module

public import GIMachine.Encoding.Access
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Materializing an entire permutation from a pointwise program

Register 1 receives the table, register 2 counts down, register 3 holds
the argument and then the result, and register 4 is scratch space. The
pointwise program may depend on tables in register 0 and registers 5 up.
-/

namespace GI.RAM

variable {n : Nat}

def Outside (original s : State) : Prop :=
  ∀ i, i = 0 ∨ 5 ≤ i → s.reg i = original.reg i

theorem Outside.refl (s : State) : Outside s s := fun _ _ => rfl

theorem Outside.set {s t : State} (h : Outside s t) {j : Nat} (hj : 1 ≤ j) (hj' : j ≤ 4)
    (w : Bits) : Outside s (t.set j w) :=
  fun i hi => (State.set_other _ (by omega) _).trans (h i hi)

def ComputesEntry (original : State) (p : Program) (σ : Equiv.Perm (Fin n)) (fee : Nat) : Prop :=
  ∀ (s : State), Outside original s → s.reg 4 = [] →
    ∀ x : Fin n, s.reg 3 = ones (x.val + 1) →
      ∃ c, Executes p s (s.set 3 (ones ((σ x).val + 1))) c ∧ c ≤ fee

def firstEntries (σ : Equiv.Perm (Fin n)) (m : Nat) (hm : m ≤ n) : Bits :=
  fields (List.ofFn fun i : Fin m => (σ (i.castLE hm)).val + 1)

theorem firstEntries_succ (σ : Equiv.Perm (Fin n)) (m : Nat) (hm : m + 1 ≤ n) :
    firstEntries σ (m+1) hm =
      firstEntries σ m (by omega) ++ Codec.nat.put ((σ ⟨m, hm⟩).val + 1) := by
  unfold firstEntries fields
  rw [List.ofFn_succ', List.concat_eq_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

theorem firstEntries_self (σ : Equiv.Perm (Fin n)) :
    firstEntries σ n le_rfl = entries σ := by
  change fields (List.ofFn fun i => (σ i).val + 1) = _
  have e := List.map_ofFn (f := (⇑σ)) (g := fun i : Fin n => i.val + 1)
  unfold entries fields
  rw [show (fun i => (σ i).val + 1) = (fun i : Fin n => i.val + 1) ∘ (⇑σ) from rfl,
    ← e, List.flatMap_map]
  rfl

def writeStep (p : Program) : Program :=
  .seq (copy 2 3 4) (.seq p (.seq (prependUnary 3 1) (.op (.pop 2))))

def writeEntries (p : Program) := Program.loop (.nonempty 2) (writeStep p)

variable {initial : State} {p : Program} {σ : Equiv.Perm (Fin n)} {fee : Nat}

theorem writeStep_exec (op : ComputesEntry initial p σ fee) (s : State) (hs : Outside initial s)
    (m : Nat) (hm : m < n) (hc : s.reg 2 = ones (m+1)) (ha : s.reg 3 = []) (ht : s.reg 4 = []) :
    ∃ c, Executes (writeStep p) s
      ((s.set 2 (ones m)).set 1 (Codec.nat.put ((σ ⟨m,hm⟩).val + 1) ++ s.reg 1)) c ∧
      c ≤ 18 * n + fee + 10 := by
  have cp := copy_exec s (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide) ht
  rw [hc, ha, List.append_nil, ones_length] at cp
  obtain ⟨c, exec, bound⟩ := op _ (hs.set (j := 3) (by decide) (by decide) (ones (m+1)))
    (by simp [ht]) ⟨m, hm⟩ (by simp)
  have h := cp.seq (exec.seq ((prependUnary_exec _ (show 3 ≠ 1 by decide)
    ((σ ⟨m,hm⟩).val + 1) (State.set_here ..)).seq (Executes.op _ (.pop 2))))
  simp [Op.apply, Op.cost, hc, ones_succ, s.set_eq ha, State.swap_set _ (show 1 ≠ 2 by decide)] at h
  exact ⟨_, h, by omega⟩

theorem writeEntries_exec (op : ComputesEntry initial p σ fee) (s : State) (hs : Outside initial s)
    (m : Nat) (hm : m ≤ n) (hc : s.reg 2 = ones m) (ha : s.reg 3 = []) (ht : s.reg 4 = []) :
    ∃ c, Executes (writeEntries p) s
      ((s.set 2 []).set 1 (firstEntries σ m hm ++ s.reg 1)) c ∧
      c ≤ m * (18 * n + fee + 11) + 1 := by
  induction m generalizing s with
  | zero =>
    have e : firstEntries σ 0 hm = [] := rfl
    rw [e, List.nil_append, s.set_eq (show s.reg 2 = [] from hc), State.set_id]
    exact ⟨1, .loop_stop (by simp [Test.eval, hc]), by simp⟩
  | succ m ih =>
    obtain ⟨c, step, hstep⟩ := writeStep_exec op s hs m hm hc ha ht
    have frame := (hs.set (j := 2) (by decide) (by decide) (ones m)).set
      (j := 1) (by decide) (by decide) (Codec.nat.put ((σ ⟨m,hm⟩).val + 1) ++ s.reg 1)
    obtain ⟨t, rest, hrest⟩ := ih _ frame (by omega) (by simp) (by simp [ha]) (by simp [ht])
    have h := Executes.loop_step (b := .nonempty 2) (by simp [Test.eval, hc, ones_succ]) step rest
    simp only [State.swap_set _ (show 1 ≠ 2 by decide), State.set_set, State.set_here] at h
    rw [firstEntries_succ, List.append_assoc, Nat.succ_mul]
    exact ⟨_, h, by omega⟩

end GI.RAM
