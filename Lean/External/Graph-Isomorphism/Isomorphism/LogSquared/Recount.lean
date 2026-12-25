module

public import Isomorphism.LogSquared.Evaluator

@[expose] public section

/-!
# A second count of the same execution

The replay below does not call `step`, `run` or `Op.cost`. Each transition
contributes one tick. Each memory access also contributes one data bit
and the full length of its address in the state *before* the access.
The reader can check the statement `Recounted` without unpacking the graph
reduction. The equivalence at the end uses the same program and exponents.
-/

set_option autoImplicit false
namespace GI.LogSquared.Recount
open GI.RAM

structure Counts where
  ticks : ℕ
  reads : ℕ
  writes : ℕ
  addressBits : ℕ

def Counts.total (x : Counts) := x.ticks + x.reads + x.writes + x.addressBits

def record (p : Program) (s : State) (x : Counts) : Counts :=
  match p with
  | .op (.load a _) => ⟨x.ticks + 1, x.reads + 1, x.writes, x.addressBits + (s.reg a).length⟩
  | .op (.store a _) => ⟨x.ticks + 1, x.reads, x.writes + 1, x.addressBits + (s.reg a).length⟩
  | _ => { x with ticks := x.ticks + 1 }

def advance (p : Program) (k : List Program) (s : State) : Config :=
  match p with
  | .skip => ⟨k, s⟩
  | .op a => ⟨k, a.apply s⟩
  | .seq v w => ⟨v :: w :: k, s⟩
  | .branch t y n => ⟨(if t.eval s then y else n) :: k, s⟩
  | .loop t b => ⟨if t.eval s then b :: p :: k else k, s⟩

def replay : ℕ → Config → Option (Counts × State)
  | _, ⟨[], s⟩ => some (⟨0, 0, 0, 0⟩, s)
  | 0, ⟨_ :: _, _⟩ => none
  | fuel + 1, ⟨p :: k, s⟩ =>
    (replay fuel (advance p k s)).map fun r => (record p s r.1, r.2)

def Recounted (p : Program) (a b : ℕ) : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
    Presents r G → Presents s H →
    let input := encodeInput r s
    let d := max r.degree s.degree
    let bound := 2 ^ (a * (Nat.clog 2 (d + 2))^2) * (n + 2)^b
    ∃ (x : Counts) (final : State) (z : FullReply n),
      replay bound ⟨[p], State.initial input⟩ = some (x, final) ∧
      input.length + x.ticks + x.reads + x.writes + x.addressBits + (final.reg 1).length ≤ bound ∧
      (Codec.fullReply n).decode (final.reg 1) = some z ∧ FullCorrect G H z

theorem sameNext (p : Program) (k : List Program) (s : State) :
    advance p k s = (step p k s).2 := by
  cases p <;> rfl

theorem sameCost (p : Program) (k : List Program) (s : State) (x : Counts) :
    (record p s x).total = (step p k s).1 + x.total := by
  cases p with
  | op o => cases o <;> simp only [record, step, Counts.total, Op.cost] <;> omega
  | _ => simp only [record, step, Counts.total]; omega

theorem sameRun (f : ℕ) (c : Config) :
    (replay f c).map (fun r => (r.1.total, r.2)) = run f c := by
  induction f generalizing c with
  | zero => rcases c with ⟨_ | _, _⟩ <;> rfl
  | succ f ih =>
    rcases c with ⟨_ | ⟨p,k⟩,s⟩
    · rfl
    rw [replay, run, sameNext]
    have price := sameCost p k s
    cases he : step p k s with
    | mk cost cfg =>
      rw [he] at price
      dsimp only
      rw [← ih]
      cases replay f cfg with
      | none => rfl
      | some r => simp only [Option.map_some, price]

theorem recount_iff (p : Program) (a b : ℕ) : FullBound p a b ↔ Recounted p a b := by
  rw [measured_iff]
  constructor
  · intro h n G H r s hr hs
    obtain ⟨c,t,z,u,w,e,j⟩ := h n G H r s hr hs
    rw [← sameRun,Option.map_eq_some_iff] at u
    obtain ⟨⟨x,t'⟩,v,eq⟩ := u
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨x,t',z,v,?_,((Codec.fullReply n).decode_iff).mpr e,j⟩
    simpa only [Counts.total,Nat.add_assoc,LogSquaredBudget,actualDegree] using w
  intro h n G H r s hr hs
  obtain ⟨x,t,z,u,w,e,j⟩ := h n G H r s hr hs
  refine ⟨x.total,t,z,?_,?_,((Codec.fullReply n).decode_iff).mp e,j⟩
  · rw [← sameRun,LogSquaredBudget,actualDegree,u]
    rfl
  simpa only [Counts.total,Nat.add_assoc,LogSquaredBudget,actualDegree] using w

end GI.LogSquared.Recount
