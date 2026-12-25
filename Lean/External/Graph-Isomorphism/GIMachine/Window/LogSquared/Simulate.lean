module

public import GIMachine.Stacks.Binary
public import Workspace.Turing.TM.Main
public import Workspace.Turing.Core.Main
public import Workspace.Turing.Lib.Main

@[expose] public section

/-!
# Reusable bit RAM blocks for log-cost programs

Keep the concrete simulator to expose its two distinct ports. The halt
phase empties every work stack, including the return stack. Its length is
linear in the input and in the total number of pushes.
-/

namespace GI.RAM.Inherited
open GI.Turing GI.Turing.TM Stacks

theorem separate (P : SM.Program) : (tmAux P).tm.k₀ ≠ (tmAux P).tm.k₁ := by
  change K.inp ≠ K.out
  intro h
  cases h

theorem simulate {P : SM.Program} {x y : Bits} {S : ℕ} (h : SM.Halts P x y S) :
    Nonempty (_root_.Turing.TM2OutputsInTime (tmAux P).tm
      (x.map (tmAux P).inputAlphabet.invFun)
      (some (y.map (tmAux P).outputAlphabet.invFun))
      ((maxPush P + 1) * ((P.length + 4)*S) + x.length + 12)) := by
  obtain ⟨c, hs, halt, hout⟩ := h
  obtain ⟨cfg,t,rel,first,ht⟩ := steps_sim hs (rel_init P x)
  obtain ⟨u,last,hu⟩ := halt_sim rel halt
  have hlen := reachesIn_totalLen_le first
  rw [totalLen_initList] at hlen
  refine ⟨⟨⟨t+u, ?_⟩, ?_⟩⟩
  · rw [show x.map (tmAux P).inputAlphabet.invFun = x from List.map_id x,
      show y.map (tmAux P).outputAlphabet.invFun = y from List.map_id y, ← hout]
    exact first.trans last
  · change t + u ≤ _
    have hm := Nat.mul_le_mul_left (maxPush P + 1) ht
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega

theorem stack_block (P : SM.Program) (ports : Ports) :
    ∃ (p : Program) (a : ℕ), ∀ (x y : Bits) (S : ℕ), SM.Halts P x y S →
      ∀ s, ports.ready s →
        RunsTo p (s.set ports.input (Binary.word x)) (s.set ports.output (Binary.word y))
          (a * (S + x.length + 1)) := by
  let C := Adapter.overhead (tmAux P) Binary.book Binary.book ports
  refine ⟨Adapter.block (tmAux P) Binary.book Binary.book ports,
    C * ((maxPush P+1)*(P.length+4)+13), fun x y S h s hs => ?_⟩
  obtain ⟨r⟩ := simulate h
  refine (Adapter.call (tmAux P) Binary.book Binary.book (separate P) r ports hs).mono ?_
  rw [Nat.mul_assoc C]
  apply Nat.mul_le_mul_left
  rw [← Nat.mul_assoc]
  generalize (maxPush P + 1) * (P.length + 4) = m
  rw [Nat.add_mul, Nat.mul_add m, Nat.mul_add m]
  omega

theorem machine_block (M : Machine.Program) (ports : Ports) :
    ∃ (p : Program) (a b : ℕ), ∀ (x : Bits) fuel mem r T,
      Machine.run M (rawInput x) fuel = some (mem,r,T) →
      ∀ s, ports.ready s →
        RunsTo p (s.set ports.input (Binary.word x))
          (s.set ports.output (Binary.word (rawOutput mem r)))
          (a * (T + x.length + mem r + 2)^b) := by
  obtain ⟨P,c,k,hP⟩ :=
    simulatesRAM_of frontEnd backEnd (coreSim_of arithBlocks lookupBlock) M
  obtain ⟨p,a,hp⟩ := stack_block P ports
  refine ⟨p,a*(c+1),k+1,fun x fuel mem r T h s hs => ?_⟩
  obtain ⟨S,halt,hS⟩ := hP x fuel mem r T h
  refine (hp _ _ S halt s hs).mono ?_
  rw [Nat.mul_assoc, Nat.add_mul c, Nat.one_mul]
  apply Nat.mul_le_mul_left
  have ht := Nat.le_self_pow (Nat.succ_ne_zero k) (T + x.length + mem r + 2)
  have hk := Nat.mul_le_mul_left c (Nat.pow_le_pow_right
    (show 0 < T + x.length + mem r + 2 by omega) (Nat.le_succ k))
  simp only [Nat.succ_eq_add_one] at ht hk
  omega

end GI.RAM.Inherited
