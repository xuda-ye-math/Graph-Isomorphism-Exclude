module

public import GIE.Machine.Routine

@[expose] public section

/-!
# A bounded loop with state-dependent subroutine calls

Both the position and the immutable input survive the body. Only the
preceding state is supplied. No transcript or length bound is supplied to
the program. An upper bound on intermediate states is used only for cost.
-/

namespace GIE.Machine

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels GI.LogSquared.Feedback

universe u v

variable {ι : Type u} {x y : ι → Bits} {N d m : ι → ℕ} {k : ℕ}

def Count (x : ι → Bits) (m : ι → ℕ) : Prop :=
  ∀ {α : Type} {Γ : Context α} (f : α → ι), Word Γ (fun a => x (f a)) →
    Num Γ (fun a => m (f a))

theorem Count.paid (h : Count x m) (hp : Paid N d (fun i => (x i).length)) : Paid N d m := by
  have a : Transform x (fun i => Codec.nat.put (m i)) := fun f hw => (h f hw).put
  exact (output_paid (transform (k := 0) (y := fun i => Codec.nat.put (m i)) a hp) hp).mono (g := m) fun i => by
    rw [Codec.nat_length]; omega

abbrev Positions (m : ι → ℕ) := Σ i, Fin (m i)

def atIndex (x : Bits) (j : ℕ) := Codec.nat.put j ++ x

def stage (x : Bits) (j : ℕ) (s : Bits) := atIndex (pair x s) j

private def tape (x : Bits) (m j : ℕ) (s : Bits) := decide (j < m) :: stage x j s

theorem stage_length (x : Bits) (j : ℕ) (s : Bits) :
    (stage x j s).length = j + 1 + (2*x.length+1+s.length) := by
  rw [stage,atIndex,List.length_append,Codec.nat_length,pair_length]

section
variable {α : Type} {Γ : Context α} {a b : α → Bits} {j n : α → ℕ}

theorem readStage (h : Word Γ (fun i => stage (a i) (j i) (b i))) :
    Num Γ j ∧ Word Γ a ∧ Word Γ b :=
  ⟨(readNat h).1,readPair (readNat h).2⟩

theorem makeStage (ha : Word Γ a) (hj : Num Γ j) (hb : Word Γ b) :
    Word Γ (fun i => stage (a i) (j i) (b i)) :=
  hj.put.append (writePair ha hb)

private theorem readTape (h : Word Γ (fun i => tape (a i) (n i) (j i) (b i))) :
    Num Γ j ∧ Word Γ a ∧ Word Γ b :=
  readStage ((h.drop (Num.const _ 1)).congr fun _ => rfl)

private theorem makeTape (ha : Word Γ a) (hn : Num Γ n) (hj : Num Γ j) (hb : Word Γ b) :
    Word Γ (fun i => tape (a i) (n i) (j i) (b i)) := by
  apply ((Word.iteLt hj hn (Word.bit _ true) (Word.bit _ false)).append
    (makeStage ha hj hb)).congr
  intro i
  split <;> rename_i h <;> simp [tape,h]

end

variable {s : ι → ℕ → Bits}

def Limited (N d m : ι → ℕ) (s : ι → ℕ → Bits) :=
  Paid (fun z : Positions m => N z.1) (fun z => d z.1) (fun z => (s z.1 z.2.val).length)

theorem limited {v : ι → ℕ} (h : Paid N d v) (b : ∀ i j, j < m i → (s i j).length ≤ v i) :
    Limited N d m s :=
  (pull_paid h (fun z : Positions m => z.1)).mono fun z => b _ _ z.2.isLt

theorem Routine.loop (hm : Count x m) (init : Transform x (fun i => s i 0))
    (bound : Limited (fun i => (x i).length) d m s)
    (body : Routine (k+1) (fun z : Positions m => d z.1)
      (fun z => stage (x z.1) z.2.val (s z.1 z.2.val))
      (fun z => s z.1 (z.2.val+1))) :
    Routine k d x (fun i => s i (m i)) := by
  let w i j := tape (x i) (m i) j (s i j)
  let N i := (x i).length
  have hw : Transform x (fun i => w i 0) :=
    fun f h => makeTape h (hm f h) (Num.const _ 0) (init f h)
  have step : Routine k (fun z : Positions m => d z.1)
      (fun z => w z.1 z.2.val) (fun z => w z.1 (z.2.val+1)) := by
    refine (body.call (fun z => atIndex (x z.1) z.2.val) ?_ ?_).post ?_
    · intro α Γ e h
      obtain ⟨hj,hx,_⟩ := readTape h
      exact hj.put.append hx
    · intro α Γ e h
      exact (h.drop (Num.const _ 1)).congr fun _ => rfl
    · intro α Γ e h
      obtain ⟨h₁,h₂⟩ := readPair h
      obtain ⟨hj,hx⟩ := readNat h₁
      exact makeTape hx (hm (fun a => (e a).1) hx) (hj.add (Num.const Γ 1)) h₂
  have hv : Paid N d m := hm.paid (.input _ _)
  have price : Limited N d m w := by
    have pre := ((hv.add ((Paid.const N d 2).mul (.input N d))).add (.const _ _ 3))
    apply ((pull_paid pre (fun z : Positions m => z.1)).add bound).mono
    intro z
    simp only [w,tape,List.length_cons,stage_length,N]
    have := z.2.isLt
    omega
  have runs := iterate (w := w) hv (step.cost price)
    (fun _ _ h => decide_eq_true h) (fun i => decide_eq_false (Nat.lt_irrefl (m i)))
  exact ((Routine.poly hw).trans (Routine.resize runs
    ((Paid.input _ _).mono fun i => by
      simp only [N,w,tape,List.length_cons,stage_length]; omega))).post fun _ h =>
        (readTape h).2.2

end GIE.Machine
