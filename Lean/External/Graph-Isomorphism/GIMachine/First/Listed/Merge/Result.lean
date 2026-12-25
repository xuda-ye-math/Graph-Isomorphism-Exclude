module

public import GIMachine.First.Listed.Merge.Word
public import GIMachine.First.Restrict.Job
public import GIMachine.First.Meet.Prices

@[expose] public section

/-!
# The finite-bit merger for listed alternatives

One program performs the merge and compresses the resulting generator
list. A single polynomial works for all group presentations, permutation
degrees, list lengths and numbers of registers saved by the caller.
-/

noncomputable section

namespace GI.RAM.First.Listed.Merge

open GI.Faithful GI.Tables Formula

structure Job where
  degree : ℕ
  cells : Bits
  result : Option (GeneratorCoset (Perm degree))
  exact : raw degree cells = Meet.tag result

namespace Job

def query (x : Job) := Codec.nat.put x.degree ++ x.cells

def answer (x : Job) := Restrict.compactBits x.result

theorem answer_word : Word (Restrict.single query) answer := by
  have h := Restrict.input query
  have hp : Num (Restrict.single query) Job.degree :=
    h.headField.congr (fun _ => field_zero _ _)
  have hw : Word (Restrict.single query) Job.cells :=
    (h.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  exact Restrict.compact_word hp (r := Job.result) ((raw_word hp hw).congr Job.exact)

variable {G : Type} [Group G] {d p : ℕ} (R : Numbered d p G) (zs : List (Answer G))

def ofInput : Job :=
  ⟨p,stream R zs,(GeneratorCoset.merge zs).map (GeneratorCoset.project R.action),raw_eq R zs⟩

theorem answer_eq : (ofInput R zs).answer = merged R zs := by
  change (Payload.cosetCodec p).option.put (Window.compact
    ((GeneratorCoset.merge zs).map (GeneratorCoset.project R.action))) = _
  rw [Restrict.compact_project]
  rfl

theorem arithmetic (p m : ℕ) :
    p+1+(m+1+m*(p+2)^5)+1 ≤ (16+p+m)^6 := by
  let n := 16+p+m
  have a : p+2 ≤ n := by unfold n; omega
  have b : m+1 ≤ n := by unfold n; omega
  have h := Nat.mul_le_mul_left m (Nat.pow_le_pow_left a 5)
  have h' := Nat.le_self_pow (by decide : 5 ≠ 0) n
  calc
    _ ≤ m*n^5 + n^5 := by unfold n at *; omega
    _ = (m+1)*n^5 := by rw [Nat.succ_mul]
    _ ≤ n*n^5 := Nat.mul_le_mul_right _ b
    _ = _ := (pow_succ' n 5).symm

theorem size (h : ∀ z ∈ zs, Compact p z) :
    (ofInput R zs).query.length + 1 ≤ (16+p+zs.length)^6 := by
  have e := (Payload.cosetCodec p).option.list_length_le
    (zs.map (fun z => z.map (GeneratorCoset.project R.action))) ((p+2)^5) (by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact Meet.tag_length _ (Meet.projected_compact R.action _ (h y hy)))
  rw [List.length_map] at e
  change (Codec.nat.put p ++ stream R zs).length + 1 ≤ _
  rw [List.length_append,Codec.nat_length]
  exact (Nat.add_le_add_right (Nat.add_le_add_left e _) _).trans (arithmetic _ _)

end Job

theorem available : Nonempty Merger := by
  obtain ⟨P,A,b,run⟩ := Restrict.single_program Job.answer_word
  refine ⟨P,fun _ => A,6*b,?_⟩
  intro k G inst d p R zs small s _ high
  have step := run k (Job.ofInput R zs) s high
  rw [Job.answer_eq] at step
  have h := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Job.size R zs small) b)
  rw [← Nat.pow_mul] at h
  exact step.mono h

def merger : Merger := Classical.choice available

end GI.RAM.First.Listed.Merge
