module

public import Isomorphism.SingleExponential.Projection.Linear.Visible
public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Framed

@[expose] public section

/-!
# External comparison and return

An interpreter step either completes internally or emits a position
and a paired coset. On the latter branch the program saves the input
packet together with the interpreter stack, runs the supplied affine
subroutine, shortens its reply and restores the state.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Linear

open Formula First.Restrict
open GI.RAM.Quartic.Aligned.Common

open GI.RAM.QuarticProjection.Inflation.Linear (Flow)

variable {i k : ℕ} {α β : Type} {Γ : Context α}

def HasLeaf (k : ℕ) (x : α → Job i) : Prop :=
  ∀ {β : Type} (e : β → α) (j : ∀ b, Fin (x (e b)).M.q) (p : ∀ b, (x (e b)).M.Pair),
    (∀ b, (x (e b)).P (j b) (p b)) →
    Flow k (fun b => (x (e b)).degree) (fun b => (x (e b)).budget)
      (fun b => request (x (e b)).N (x (e b)).t (x (e b)).B (x (e b)).U (j b) (p b))
      (fun b => (x (e b)).M.answer ((x (e b)).L (j b) (p b)))

theorem HasLeaf.pull {x : α → Job i} (leaf : HasLeaf k x) (e : β → α) : HasLeaf k (x ∘ e) :=
  fun {_} f => leaf (e ∘ f)

namespace Job

def flag (x : Job i) (s : x.M.State) := (x.M.request s).isSome

def tail (x : Job i) (s : x.M.State) :=
  Driver.frame x.input ++ (x.M.forward x.L s).tail

def save (x : Job i) (s : x.M.State) :=
  Driver.frame x.input ++ x.M.stack s.2

variable (x : α → Job i) (s : ∀ a, (x a).M.State)

theorem forward (h : Word Γ (fun a => (x a).block (s a))) :
    Word Γ (fun a => (x a).flag (s a) :: (x a).tail (s a)) := by
  unfold block at h
  obtain ⟨u,w⟩ := Fields.split h
  have go := Listed.forward (fun a => (x a).M) (fun a => (x a).L) s (data x u) w
  have b := go.iteTop (Word.bit Γ true) (Word.bit Γ false)
  refine (b.append (Listed.Parts.frame u (go.drop (Num.const Γ 1)))).congr ?_
  intro a
  rw [flag,tail,Listed.Model.forward]
  cases (x a).M.request (s a) with
  | none => rfl
  | some z => cases z; rfl

variable (j : ∀ a, Fin (x a).M.q) (p : ∀ a, (x a).M.Pair)
    (sent : ∀ a, (x a).M.request (s a) = some (j a,p a))

include sent

theorem begin_call (h : Word Γ (fun a => (x a).tail (s a))) :
    Word Γ (fun a => Driver.frame ((x a).save (s a)) ++
      request (x a).N (x a).t (x a).B (x a).U (j a) (p a)) := by
  have raw := h.congr (g := fun a => Driver.frame (x a).input ++
    (Driver.frame ((x a).M.stack (s a).2) ++
      (Codec.nat.put (j a).val ++ (x a).M.coset (p a)))) (fun a => by
        rw [tail,Listed.Model.forward,sent]
        rfl)
  obtain ⟨header,more⟩ := Fields.split raw
  obtain ⟨stack,arg⟩ := Fields.split more
  obtain ⟨hc,lb,ub,_⟩ := unpack x header
  exact Listed.Parts.frame (Listed.Parts.frame header stack)
    (Listed.Parts.frame hc (Listed.Parts.frame lb (Listed.Parts.frame ub arg)))

theorem end_call (h : Word Γ (fun a => Driver.frame ((x a).save (s a)) ++
      (x a).M.answer ((x a).L (j a) (p a)))) :
    Word Γ (fun a => (x a).block ((x a).M.move (x a).L (s a))) := by
  obtain ⟨saved,z⟩ := Fields.split h
  unfold save at saved
  obtain ⟨header,stack⟩ := Fields.split saved
  have r := Listed.resume (fun a => (x a).M) (fun a => (s a).2)
    (fun a => (x a).L (j a) (p a)) (data x header).hn (Listed.Parts.frame stack z)
  refine (Listed.Parts.frame header r).congr ?_
  intro a
  rw [block,Listed.Model.move_request _ _ _ _ _ (sent a)]

theorem external (h : ∀ a, (x a).M.Valid (x a).P (s a)) (leaf : HasLeaf (k+1) x) :
    Flow k (fun a => (x a).degree) (fun a => (x a).budget)
      (fun a => (x a).tail (s a)) (fun a => (x a).block ((x a).M.move (x a).L (s a))) := by
  have call := leaf id j p (fun a => h a _ _ (sent a))
  exact (Flow.word (begin_call x s j p sent (First.Restrict.input _))).seq
    ((call.framed (fun a => (x a).save (s a))).seq
      (Flow.word (end_call x s j p sent (First.Restrict.input _))))

end Job
end GI.RAM.QuarticProjection.SingleExponential.Inflation.Linear
