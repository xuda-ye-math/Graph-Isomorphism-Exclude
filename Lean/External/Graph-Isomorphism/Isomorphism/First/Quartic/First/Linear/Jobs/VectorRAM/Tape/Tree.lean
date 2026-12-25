module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Tape.Visit

@[expose] public section

/-!
# A polynomial script for a bounded binary descent

The width of a frame and an upper bound on the dimension suffice.
Both are runtime inputs. The sequence of calls, its exact length and
the exact dimension are used only in the verification.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Tape

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α β : Type} {Γ : Formula.Context α}

open GI.RAM.First.Image GI.RAM.First.Labels

variable {u v : α → Bits} {l : α → Script}

theorem tree {p : α → Ports} {B d N : α → ℕ}
    (enter : Executes Γ (fun i => (p i).enter))
    (resume : Executes Γ (fun i => (p i).resume))
    (hb : Num Γ B) (hn : Num Γ N) (hd : ∀ i, d i ≤ N i)
    (start : Word Γ u) (visit : ∀ i, Visit (p i) (B i) (d i) (u i) (l i) (v i)) :
    Plays Γ l v := by
  let K := fun i => 4*N i
  let M := fun i => (N i+1)*B i
  have trace (i : α) :
      ∃ n ≤ K i, Path (p i).step (M i) (call (u i)) (l i) (back (v i)) n := by
    obtain ⟨n,hn,h⟩ := visit i []
    simp only [List.append_nil,List.length_nil,Nat.add_zero] at h
    exact ⟨n,by have := hd i; unfold K; omega,
      h.enlarge (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hd i) _))⟩
  have a := replay (R := fun i => (p i).step) (B := M) (N := K)
    (Ports.execute (p := p) enter resume) (write false start)
    ((Num.const Γ 4).mul hn) ((hn.add (Num.const Γ 1)).mul hb) trace
    (fun i => (p i).stay (v i))
  apply a.finish
  intro β f hw
  have w := hw.append (Word.const _ [])
  exact (read (tag := fun _ => true) (u := fun i => v (f i)) (v := fun _ => []) w).2.1

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Tape

