module

public import GIMachine.First.Compress.Procedure

@[expose] public section

/-!
# Combined trace and serialization price

The previous one-list estimate includes the size of a representative
on both sides. This also pays for the bare generator list. All three
charges use the same degree and their individual list lengths.
-/

namespace GI.RAM.First.Compress

open Window GraphIso GraphIso.Cost GraphIso.TM GI.Faithful.Window.Closed

variable {n : ℕ} (gs : List (Window.Table n)) (a b : GeneratorCoset (Window.Table n))

private theorem rows_le (gs : List (Window.Table n)) {m : ℕ} (h : gs.length ≤ m) :
    (ser Ty.gens (Compact.rows gs)).length ≤ Compact.width n m := by
  have hg := gens_size (Compact.rows_valid gs)
  rw [Compact.rows_length] at hg
  apply hg.trans
  have hl := Nat.mul_le_mul_right (permSize n+1) h
  unfold Compact.width
  omega

theorem request_length :
    (ser Input (request gs a b)).length ≤ Compact.width n b.generators.length +
      (Compact.width n a.generators.length + Compact.width n gs.length) := by
  change (ser Compact.Input (Compact.instanceData b.generators b.rep) ++
    (ser Compact.Input (Compact.instanceData a.generators a.rep) ++
      ser Ty.gens (Compact.rows gs))).length ≤ _
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Compact.input_length _ _)
    (Nat.add_le_add (Compact.input_length _ _) (rows_le _ le_rfl))

theorem response_length :
    (ser Output (response gs a b)).length ≤ Compact.width n b.generators.length + 1 +
      (Compact.width n a.generators.length + 1 + Compact.width n gs.length) := by
  change (ser Compact.Output (Compact.replyData (compressGenerators b.generators) b.rep) ++
    (ser Compact.Output (Compact.replyData (compressGenerators a.generators) a.rep) ++
      ser Ty.gens (Compact.rows (compressGenerators gs)))).length ≤ _
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Compact.output_length _ _)
    (Nat.add_le_add (Compact.output_length _ _) (rows_le _ (Compact.short_length gs)))

theorem estimate_le (n m v : ℕ) (hn : n+1 ≤ v) (hm : m+1 ≤ v) :
    Compact.estimate n m ≤ 300 * v^8 := by
  rw [show 8 = 6+2 from rfl,pow_add,← Nat.mul_assoc,Compact.estimate]
  gcongr

theorem trace :
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote) (entry Ty.denote (request gs a b))
        (response gs a b) tr ∧
      tr.localCost + (ser Input (request gs a b)).length +
        (ser Output (response gs a b)).length + 1 ≤ 909 * volume gs a b ^ 8 := by
  obtain ⟨tr,hr,ht,_⟩ := entry_run gs a b
  rw [Trace.cost_empty] at ht
  refine ⟨tr,hr,?_⟩
  have hu (m : ℕ) (hm : m+1 ≤ volume gs a b) :=
    (Compact.total_le n m).trans (estimate_le _ _ _ (by unfold volume; omega) hm)
  have hg := hu gs.length (by unfold volume; omega)
  have ha := hu a.generators.length (by unfold volume; omega)
  have hb := hu b.generators.length (by unfold volume; omega)
  have h₁ := request_length gs a b
  have h₂ := response_length gs a b
  have h₃ : 1 ≤ volume gs a b ^ 8 := Nat.one_le_pow 8 _ (by unfold volume; omega)
  omega

end GI.RAM.First.Compress
