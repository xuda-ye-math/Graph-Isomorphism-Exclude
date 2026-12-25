module

public import Isomorphism.LogSquared.ProjectionRAM.Input
public import Isomorphism.First.Alternative.Short.Compress.Reply
public import Isomorphism.LogSquared.WideRAM.Rates

@[expose] public section

/-! # Converting the outer projection to one position and restoring the exact word -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

structure One (j : ℕ) where
  x : Engine.Sample
  N : ℕ
  size : SmallIndex j N x.t
  small : x.j.measure ≤ N

namespace One

variable (q : One j)

def body := header q.N q.x.j.payload.encode
def input := header q.x.d q.body
def output (y : q.x.t.Reply) := q.x.j.encodeReply (q.x.j.recoverSingle q.x.hd y)

end One

structure Query (w j : ℕ) where
  d : ℕ
  hd : 5 ≤ d
  N : ℕ
  t : TopQuestion (width d w)
  bound : SmallIndex j N t

namespace Query

variable (z : Query w j)

def body := project z.N z.t

def fold : One (j+6) where
  x := ⟨width z.d w,z.hd.trans (width_lower _ _),Listed.folded z.t⟩
  N := z.N^195
  size := Listed.packed z.t _ z.bound
  small := (Listed.size_folded z.t).trans ((Nat.pow_le_pow_left z.bound.1 _).trans
    (Nat.pow_le_pow_right ((by decide : 1 ≤ 16).trans (z.t.min_measure.trans z.bound.1))
      (by decide : 15 ≤ 195)))

def reply (y : z.fold.x.t.Reply) := Listed.read z.t z.fold.x.hd y

theorem correct {y : z.fold.x.t.Reply} (hy : z.fold.x.t.Exact y) : z.t.Good (z.reply y) :=
  Listed.good z.t _ hy

theorem output (y : z.fold.x.t.Reply) :
    answer z.t (z.reply y) = z.fold.output y :=
  congrArg (Payload.cosetCodec z.t.points).option.put
    ((Listed.model z.t).recover_numbered ((Listed.folded z.t).recoverSingle z.fold.x.hd y))

theorem size : z.body.length ≤ (z.N+2)^2 := by
  have h := z.bound.1
  rw [body,project,List.length_append,Codec.nat_length]
  unfold TopQuestion.measure at h
  rw [sq,Nat.mul_add,Nat.add_mul]
  omega

theorem send {y : α → Query w j} (h : Word Γ (fun i => header (y i).d (y i).body)) :
    Word Γ (fun i => (y i).fold.input) := by
  obtain ⟨hd,hb⟩ := readNat (n := fun i => (y i).d) (x := fun i => (y i).body) h
  obtain ⟨hn,p⟩ := QuarticProjection.parse_project
    (N := fun i => (y i).N) (t := fun i => (y i).t) hb
  exact (Cap.fixed_power (hd.add (Num.const _ 2)) (w+1)).put.append
    ((Cap.fixed_power hn 195).put.append (payload (t := fun i => (y i).t) p))

end Query

end GI.LogSquared.ProjectionRAM
end
