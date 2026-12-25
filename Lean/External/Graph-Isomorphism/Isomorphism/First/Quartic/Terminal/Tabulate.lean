module

public import Isomorphism.First.Quartic.Terminal.Scan

@[expose] public section

/-!
# Tabulating active jobs in index order

The table header contains the number of jobs in unary. Each job sees
its index followed by the same original input. The result is the
concatenation of all replies in index order, with the corresponding
concatenation of all request logs.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Run

open GI.RAM GI.RAM.First.Labels GI.RAM.Formula Scan

universe v

variable {ι : Type v} {B : ι → Base} (m : ι → ℕ) (x : ι → Bits)
    (y : ∀ i, Fin (m i) → Bits) (l : ∀ i, Fin (m i) → List (B i).Request)

def Scan.startAt (i : ι) (j : ℕ) :=
  tape j (m i) (x i) ((List.range j).flatMap (pad (m i) (y i)))

variable (each : Run (fun a : Σ i, Fin (m i) => B a.1)
  (fun a => Codec.nat.put a.2.val ++ x a.1) (fun a => y a.1 a.2) (fun a => l a.1 a.2))

include each in
theorem Scan.body :
    Run (fun a : Σ i, Fin (m i) => B a.1)
      (fun a => startAt m x y a.1 a.2.val)
      (fun a => decide (a.2.val+1 < m a.1) :: startAt m x y a.1 (a.2.val+1))
      (fun a => pad (m a.1) (l a.1) a.2.val) := by
  let n := fun a : Σ i, Fin (m i) => m a.1
  let j := fun a : Σ i, Fin (m i) => a.2.val
  let u := fun a : Σ i, Fin (m i) => x a.1
  let z := fun a : Σ i, Fin (m i) => (List.range a.2.val).flatMap (pad (m a.1) (y a.1))
  have run := each.withSuffix (fun a => startAt m x y a.1 a.2.val)
  have h := (run.after (x := fun a : Σ i, Fin (m i) => startAt m x y a.1 a.2.val)
    (fun e h => send n j u z e h)).before
    (z := fun a => decide (j a+1 < n a) ::
      tape (j a + 1) (n a) (u a) (z a ++ y a.1 a.2))
    (fun e h => receive n j u z (fun a => y a.1 a.2) e h)
  apply h.congr (fun _ => rfl)
  · intro a
    simp only [startAt,List.range_succ,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,pad,dite_eq_left a.2.isLt]
    rfl
  · intro a
    simp only [pad,dite_eq_left a.2.isLt]

include each in
theorem tabulate :
    Run B (fun i => Codec.nat.put (m i) ++ x i)
      (fun i => (List.finRange (m i)).flatMap (y i))
      (fun i => (List.finRange (m i)).flatMap (l i)) := by
  obtain ⟨f,hf,fy⟩ := each.length
  have hp := (((Poly.const 5).mul Poly.input).add (Poly.input.mul hf)).add (Poly.const 3)
  have run := iterate m (startAt m x y) (fun i => pad (m i) (l i)) (Scan.body m x y l each)
    hp (by
      intro i n hn hx
      simp only [startAt,tape_length] at hx
      refine ⟨by omega,fun j hj => ?_⟩
      have hy : ((List.range j).flatMap (pad (m i) (y i))).length ≤ n * f n := by
        apply le_trans (Query.flatMap_length_le _ _ (f n) ?_)
        · rw [List.length_range]
          exact Nat.mul_le_mul_right _ (by omega)
        intro t ht
        have ht' := (List.mem_range.mp ht).trans_le hj
        rw [pad,dite_eq_left ht']
        apply fy ⟨i,t,ht'⟩ n hn
        dsimp
        rw [List.length_append,Codec.nat_length]
        omega
      rw [startAt,tape_length]
      omega)
  have h := run.after (x := fun i => Codec.nat.put (m i) ++ x i) (fun e h => start m x e h)
  have finish : Transform (fun i => startAt m x y i (m i))
      (fun i => (List.finRange (m i)).flatMap (y i)) := by
    intro _ _ _ h
    exact (read h).2.2.2.congr fun _ => unpad _ _
  exact (h.before finish).congr (fun _ => rfl) (fun _ => rfl) (fun _ => unpad _ _)

end GI.Graph.FirstPlans.Frame.Layers.Active.Run
