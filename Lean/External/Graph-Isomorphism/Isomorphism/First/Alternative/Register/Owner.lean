module

public import GIMachine.Perm.Apply
public import GIMachine.Encoding.Compare
public import GIMachine.Window.Table

@[expose] public section

/-!
# A coordinate lift from the owner labels

A unary field lists the owner of every point. Slot keys are zero-based.
The program compares the owner of a point against one key. It returns
the permutation image on that slot and the original point elsewhere.
-/

namespace GI.RAM.FrameTable

open Window

variable {n m : ℕ}

def owners (o : Fin n → Fin m) : Bits :=
  fields (n :: List.ofFn (fun z => (o z).val))

def Clips (o : Fin n → Fin m) (a : Fin m) (p q : Table n) : Prop :=
  ∀ z, q z = if o z = a then p z else z

theorem owner_at (o : Fin n → Fin m) (z : Fin n) :
    ∃ front rest, front.length = z.val+1 ∧
      owners o = fields front ++ (Codec.nat.put (o z).val ++ rest) := by
  have hi : z.val+1 < (n :: List.ofFn (fun t => (o t).val)).length := by simp
  obtain ⟨l,w,hl,he⟩ := fields_at _ _ hi
  refine ⟨l,w,hl,?_⟩
  simpa [owners] using he

def scratch (s : State) :=
  s.reg 5 = [] ∧ s.reg 6 = [] ∧ s.reg 7 = [] ∧ s.reg 10 = []

def loadOwner : Program :=
  .seq (copy 3 7 4) (.seq (access 8 7 5 6) (copy 9 10 4))

def lookup : Program := access 0 3 5 6

def clipped : Program := .seq loadOwner (onEqual 7 10 lookup .skip)

variable (o : Fin n → Fin m) (a : Fin m) (s : State)
    (ho : s.reg 8 = owners o) (ha : s.reg 9 = Codec.nat.put a.val) (hs : scratch s)

include ho ha hs in
theorem loadOwner_run (z : Fin n) (hz : s.reg 3 = ones (z.val+1)) (h₄ : s.reg 4 = []) :
    RunsTo loadOwner s ((s.set 7 (ones (o z).val)).set 10 (Codec.nat.put a.val))
      (13*(z.val+1) + 19*(owners o).length + 13*(a.val+1) + 19) := by
  obtain ⟨h₅,h₆,h₇,h₁₀⟩ := hs
  have hc := copy_exec s (show 3 ≠ 7 by decide) (show 3 ≠ 4 by decide) (by decide) h₄
  rw [hz,h₇,List.append_nil,ones_length] at hc
  obtain ⟨l,w,hl,he⟩ := owner_at o z
  obtain ⟨i,hr,hb⟩ := access_exec (s.set 7 (ones (z.val+1)))
    (show 8 ≠ 5 by decide) (show 8 ≠ 6 by decide) (by decide)
    (show 7 ≠ 5 by decide) l (o z).val w (ho.trans he) (by rw [hl,State.set_here]) h₅ h₆
  rw [State.set_set] at hr
  rw [State.set_other _ (show 8 ≠ 7 by decide),ho] at hb
  have hk := copy_exec (s.set 7 (ones (o z).val))
    (show 9 ≠ 10 by decide) (show 9 ≠ 4 by decide) (by decide) h₄
  rw [State.set_other _ (show 9 ≠ 7 by decide), State.set_other _ (show 10 ≠ 7 by decide),
    ha, h₁₀, List.append_nil, Codec.nat_length] at hk
  exact (hc.seq (hr.seq hk)).within.mono (by omega)

variable {N : ℕ} (hn : n+1 ≤ N) (hm : m+1 ≤ N)
    (hl : (owners o).length ≤ N) (hw : (s.reg 0).length ≤ N)

include ho ha hs hn hm hl hw in
theorem clipped_entry (p q : Table n) (h : Clips o a p q) (w : Bits)
    (hp : s.reg 0 = (Codec.permutation n).put p ++ w) :
    ComputesEntry s clipped q (120*N) := by
  intro t ht h₄ z hz
  have ht' : scratch t := ⟨(ht 5 (by decide)).trans hs.1, (ht 6 (by decide)).trans hs.2.1,
    (ht 7 (by decide)).trans hs.2.2.1, (ht 10 (by decide)).trans hs.2.2.2⟩
  have he := loadOwner_run o a t ((ht 8 (by decide)).trans ho)
    ((ht 9 (by decide)).trans ha) ht' z hz h₄
  have hr : RunsTo (if (o z).val = a.val then lookup else Program.skip) t
      (t.set 3 (ones ((q z).val+1))) (19*N+11) := by
    simp only [h z, Fin.ext_iff]
    split
    · obtain ⟨i,hi,hb⟩ := access_head (show 0 ≠ 5 by decide) (show 0 ≠ 6 by decide)
        p z w ((ht 0 (by decide)).trans hp) hz ht'.1 ht'.2.1
      rw [ht 0 (by decide)] at hb
      exact ⟨i,hi,by omega⟩
    · rw [State.set_eq _ hz]
      exact (Executes.skip t).within.mono (by omega)
  have hc := onEqual_exec (s := (t.set 7 (ones (o z).val)).set 10 (Codec.nat.put a.val))
    (yes := lookup) (no := .skip) (x := (o z).val) (y := a.val)
    (b := 19*N + 11) (t := t.set 3 (ones ((q z).val+1)))
    (show 7 ≠ 10 by decide) (by simp) (by simp)
    (by rw [State.swap_set _ (show 10 ≠ 7 by decide), State.set_set, State.set_set,
      State.set_eq _ ht'.2.2.1, State.set_eq _ ht'.2.2.2]; exact hr)
  have bound := (he.seq hc).mono (show _ ≤ 120*N by omega)
  exact bound

end GI.RAM.FrameTable
