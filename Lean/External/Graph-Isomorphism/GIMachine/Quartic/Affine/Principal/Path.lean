module

public import GIMachine.Quartic.Affine.Principal.Chain
public import GIMachine.Quartic.Affine.Principal.Combine
public import GIMachine.Quartic.Affine.Principal.Wire
public import GIMachine.Quartic.Affine.Descent.Words

@[expose] public section

/-!
# The outer chain as a sequence of assembly queries

Each iteration keeps the original input and the current record. The
child input reuses the original unary size and its permutation degree.
After the last iteration a packed child closes the original chain.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common Descent

namespace Chain

variable {i a : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

section One

variable (z : Leaf i) (r : z.M.Restriction)

def child : Leaf i where
  d := z.d
  hd := z.hd
  N := z.N
  p := z.p
  P := z.P
  M := r.child
  m := z.m
  u := z.u.comp r.embed
  view := z.view.child r
  x := zeroJob r.child
  h := z.h.restrict r
  hn := r.positive
  hs := r.simple

def input := Driver.frame (record z.u r) ++ z.input

def response := Collect.outcome (z.u.comp r.embed)
  (stage (H z.d) (z.d+2+Nat.clog 2 z.N) r)

def path (j : ℕ) :=
  (update (H z.d) (z.d+2+Nat.clog 2 z.N))^[j] (Frame.Restriction.refl z.M z.hs z.hn)

def state (j : ℕ) := input z (path H z j)

def built := (z.M.chain (H z.d) (z.d+2+Nat.clog 2 z.N) z.hs z.hn).result

def output := chainCode z.u (built H z)

theorem apply_eq :
    applyOutcome r (stage (H z.d) (z.d+2+Nat.clog 2 z.N) r) =
      update (H z.d) (z.d+2+Nat.clog 2 z.N) r := by
  unfold update
  cases stage (H z.d) (z.d+2+Nat.clog 2 z.N) r <;> rfl

theorem next_eq (j : ℕ) :
    update (H z.d) (z.d+2+Nat.clog 2 z.N) (path H z j) = path H z (j+1) := by
  rw [path,path,Function.iterate_succ_apply']

theorem output_eq :
    Driver.frame (record z.u (path H z z.M.dimension)) ++
    (response H z (path H z z.M.dimension)).drop 1 = output H z := by
  obtain ⟨b,hb,hc⟩ := chain_eq (H z.d) (z.d+2+Nat.clog 2 z.N) z.hs z.hn
  unfold response output built
  have hstage : stage (H z.d) (z.d+2+Nat.clog 2 z.N) (path H z z.M.dimension) =
      .packed b := hb
  rw [hstage,hc]
  rfl

end One

variable {α : Type} {Γ : Context α} (z : α → Leaf i)
    (r : ∀ j, (z j).M.Restriction)

theorem prepare (h : Word Γ (fun j => input (z j) (r j))) :
    Word Γ (fun j => (child (z j) (r j)).input) := by
  unfold input at h
  obtain ⟨hr,hx⟩ := Fields.split h
  have hn := (Problem.read (fun j => (z j).toProblem) hx).1
  have hs := Recorded.read (M := fun j => (z j).M) (u := fun j => (z j).u)
    (r := r) hr
  exact hn.put.append hs.child.write

theorem advance (h : Word Γ (fun j => input (z j) (r j)))
    (ho : Word Γ (fun j => response H (z j) (r j))) :
    Word Γ (fun j => input (z j)
      (update (H (z j).d) ((z j).d+2+Nat.clog 2 (z j).N) (r j))) := by
  unfold input at h
  obtain ⟨hr,hx⟩ := Fields.split h
  have hd := (Problem.read (fun j => (z j).toProblem) hx).2
  have hs := Recorded.read (M := fun j => (z j).M)
    (u := fun j => (z j).u) (r := r) hr
  let y := fun j => stage (H (z j).d) ((z j).d+2+Nat.clog 2 (z j).N) (r j)
  have hw := combine r y hd hs ho
  apply ((Fields.frame_word hw).append hx).congr
  intro j
  dsimp only [y,input]
  rw [apply_eq H (z j) (r j)]

theorem begin_word (hx : Word Γ (fun j => (z j).input)) :
    Word Γ (fun j => state H (z j) 0) := by
  have hd := (Problem.read (fun j => (z j).toProblem) hx).2
  have hr := Recorded.start hd (fun j => (z j).hs) (fun j => (z j).hn)
  exact (Fields.frame_word hr.write).append hx

theorem end_word
    (h : Word Γ (fun j => state H (z j) (z j).M.dimension))
    (ho : Word Γ (fun j => response H (z j) (path H (z j) (z j).M.dimension))) :
    Word Γ (fun j => output H (z j)) := by
  unfold state input at h
  have hr := (Fields.split h).1
  exact ((Fields.frame_word hr).append (ho.drop (Num.const _ 1))).congr
    (fun j => output_eq H (z j))

end Chain
end GI.RAM.First.Quartic.Inflation.Affine.Principal
