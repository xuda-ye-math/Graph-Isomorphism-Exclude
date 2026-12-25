module

public import Isomorphism.First.Alternative.Register.Owner

@[expose] public section

/-!
# Emitting two permutation tables for one paired generator

Both tables read the same source and use the same retained degree.
The second table is built first so that the projection order of the
paired lift register is preserved.
-/

namespace GI.RAM.FrameTable

open Window

variable {n N : ℕ} {p : Program} {q : Table n} {s : State}

def loadCount := copy 11 2 4

theorem loadCount_run (s : State) (hn : s.reg 11 = ones n)
    (h₂ : s.reg 2 = []) (h₄ : s.reg 4 = []) :
    Executes loadCount s (s.set 2 (ones n)) (13*n+3) := by
  have he := copy_exec s (show 11 ≠ 2 by decide) (show 11 ≠ 4 by decide) (by decide) h₄
  rw [hn,h₂,List.append_nil,ones_length] at he
  exact he

def header := Program.seq loadCount (prependUnary 2 1)

theorem header_run (s : State) (hn : s.reg 11 = ones n)
    (h₂ : s.reg 2 = []) (h₄ : s.reg 4 = []) :
    Executes header s (s.set 1 (Codec.nat.put n ++ s.reg 1)) (18*n+7) := by
  have he := (loadCount_run s hn h₂ h₄).seq
    (prependUnary_exec _ (show 2 ≠ 1 by decide) n (State.set_here ..))
  rw [State.set_set,State.set_eq _ h₂, State.set_other _ (show 1 ≠ 2 by decide)] at he
  exact (show 1+(13*n+3)+(5*n+3) = 18*n+7 by omega) ▸ he

def emit (p : Program) := Program.seq loadCount (.seq (writeEntries p) header)

theorem emit_price (hn : n+1 ≤ N) :
    1 + (13*n+3) + (1 + (n*(18*n+120*N+11)+1) + (18*n+7)) ≤ 200*N^2 := by
  have hb := Nat.mul_le_mul (by omega : n ≤ N) (by omega : 18*n+120*N+11 ≤ 149*N)
  have hm := Nat.le_self_pow (by decide : 2 ≠ 0) N
  nlinarith

theorem emit_run (op : ComputesEntry s p q (120*N)) (hn : n+1 ≤ N)
    (t : State) (ht : Outside s t) (hc : t.reg 11 = ones n)
    (h₂ : t.reg 2 = []) (h₃ : t.reg 3 = []) (h₄ : t.reg 4 = []) :
    RunsTo (emit p) t (t.set 1 ((Codec.permutation n).put q ++ t.reg 1)) (200*N^2) := by
  have hl := loadCount_run t hc h₂ h₄
  obtain ⟨i,he,hb⟩ := writeEntries_exec op _ (ht.set (by decide : 1 ≤ 2) (by decide) (ones n))
    n le_rfl (State.set_here ..) h₃ h₄
  rw [State.set_set, State.set_eq _ h₂, State.set_other _ (show 1 ≠ 2 by decide),
    firstEntries_self] at he
  have hr := hl.seq (he.seq (header_run _ hc h₂ h₄))
  rw [State.set_here, State.set_set, ← List.append_assoc, ← permutation_put] at hr
  exact hr.within.mono (by have := emit_price hn; omega)

def pair (p q : Program) := Program.seq (emit q) (emit p)

def paired (g : Table n × Table n) :=
  ((Codec.permutation n).pair (Codec.permutation n)).put g

theorem pair_run {r : Program} {u v : Table n}
    (op₁ : ComputesEntry s p u (120*N)) (op₂ : ComputesEntry s r v (120*N))
    (hn : n+1 ≤ N) (hc : s.reg 11 = ones n)
    (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = []) :
    RunsTo (pair p r) s (s.set 1 (paired (u,v) ++ s.reg 1)) (1+200*N^2+200*N^2) := by
  have hr := (emit_run op₂ hn s (Outside.refl s) hc h₂ h₃ h₄).seq
    (emit_run op₁ hn _ ((Outside.refl s).set (by decide : 1 ≤ 1) (by decide) _) hc h₂ h₃ h₄)
  rw [State.set_here,State.set_set, ← List.append_assoc] at hr
  exact hr

theorem original (σ : Table n) (w : Bits) (hs : scratch s)
    (h : s.reg 0 = (Codec.permutation n).put σ ++ w) (hw : (s.reg 0).length ≤ N)
    (hn : n+1 ≤ N) : ComputesEntry s lookup σ (120*N) := by
  intro t ht h₄ z hz
  obtain ⟨i,he,hb⟩ := computes_at (by decide : (0:ℕ) = 0 ∨ 7 ≤ 0) σ w h
    hs.1 hs.2.1 t ht h₄ z hz
  exact ⟨i,he,by omega⟩

theorem identity (s : State) (hn : n+1 ≤ N) :
    ComputesEntry s .skip (1 : Table n) (120*N) := by
  intro t _ _ z hz
  change RunsTo .skip t (t.set 3 (ones (z.val+1))) (120*N)
  rw [State.set_eq _ hz]
  exact (Executes.skip t).within.mono (by omega)

end GI.RAM.FrameTable
