module

public import GIMachine.Window.Compact.Program

@[expose] public section

/-!
# Independent compression on one input word

A single fixed bit program reads a degree and an optional coset.
It returns an optional coset on the same degree with the original
representative. Its generator list contains at most n² entries.
No faithful-cover certificate or input length bound is required.
-/

noncomputable section

namespace GI.RAM.Window.Compact

open GI.Faithful

abbrev Reply (n : ℕ) := Option (GeneratorCoset (Table n))

def packet {n : ℕ} (r : Reply n) :=
  Codec.nat.put n ++ (Payload.cosetCodec n).option.put r

def count {n : ℕ} (r : Reply n) := r.elim 0 (fun a => a.generators.length)

def packetLimit (n m : ℕ) := 1 + (m+1) + (m+1)*(n+1)^2

variable {n : ℕ} (r : Reply n)

theorem count_le (a : GeneratorCoset (Table n)) (ha : r = some a) :
    a.generators.length ≤ count r := by rw [ha]; exact le_rfl

theorem count_compact : count (compact r) ≤ count r := by
  cases r with
  | none => exact le_rfl
  | some a => exact short_length a.generators

theorem length (m : ℕ) (hm : count r ≤ m) :
    ((Payload.cosetCodec n).option.put r).length ≤ packetLimit n m := by
  cases r with
  | none => exact (Nat.le_add_right 1 _).trans (Nat.le_add_right _ _)
  | some a =>
    change a.generators.length ≤ m at hm
    change (true :: ((Codec.permutation n).list.put a.generators ++
      (Codec.permutation n).put a.rep)).length ≤ _
    rw [List.length_cons,List.length_append]
    have hg := (Codec.permutation n).list_length_le a.generators ((n+1)^2)
      (fun p _ => table_length p)
    have hp := table_length a.rep
    have ht := Nat.mul_le_mul_right ((n+1)^2) hm
    rw [packetLimit,Nat.add_mul,Nat.one_mul]
    omega

theorem io :
    (packet r).length + (1 + (4*n+3)) +
      ((Payload.cosetCodec n).option.put (compact r)).length ≤ estimate n (count r) := by
  rw [packet,List.length_append,Codec.nat_length]
  have hs := length r _ le_rfl
  have ht := length (compact r) _ (count_compact r)
  have he (m : ℕ) :
      n+1 + packetLimit n m + (1 + (4*n+3)) + packetLimit n m ≤ estimate n m := by
    unfold packetLimit estimate
    ring_nf
    omega
  exact (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hs _) _) ht).trans (he _)

def external (k : ℕ) := Program.seq (readUnary 0 7) (program k)

theorem external_run (k : ℕ) :
    RunsIn (external k) (packet r) ((Payload.cosetCodec n).option.put (compact r))
      ((coefficient k + 1) * (estimate n (count r))^120) := by
  have h := readUnary_exec (State.initial (packet r)) (show 0 ≠ 7 by decide) n
    ((Payload.cosetCodec n).option.put r) rfl
  rw [show (State.initial (packet r)).reg 7 = [] from rfl,List.append_nil,
    ← Stacks.initial_word (packet r), State.set_set] at h
  have hr := h.within.seq (run_reply r (count r) (count_le r) (initial_vacant k))
  rw [Stacks.initial_word (packet r)] at hr
  refine hr.application (State.set_here ..) ?_
  have hb := (io r).trans (Nat.le_self_pow (by decide : 120 ≠ 0) _)
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem exact (r : Reply n) :
    (GeneratorCoset.interpret (compact r)).solutions = (GeneratorCoset.interpret r).solutions ∧
      ∀ a, compact r = some a → a.generators.length ≤ n*n := by
  cases r with
  | none => exact ⟨rfl,fun _ h => by contradiction⟩
  | some a =>
    constructor
    · change RightSet (listGroup (compressGenerators a.generators)) a.rep = _
      rw [listGroup_compressGenerators]
      rfl
    · intro z hz
      cases Option.some.inj hz
      exact short_count _

end GI.RAM.Window.Compact
