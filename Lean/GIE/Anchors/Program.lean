module

public import GIE.Anchors.Reply
public import GIE.Machine.Power

@[expose] public section

/-! # The two diagonal calls and the rectangular comparison -/

noncomputable section
namespace GIE.Anchors

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GI.FiniteAlgebra.Transport
open GIE.Arrays GIE.Machine GIE.Wire

variable {α : Type} {Γ : Context α} {S : CoprimeSolver}

namespace Pair

def received (S : CoprimeSolver) (u : Pair) := pair u.input (Candidate.record (u.answer S))
def hit (S : CoprimeSolver) (u : Pair) := (Codec.answer u.n).put (u.witness S)
def groupWord (S : CoprimeSolver) (u : Pair) := (Codec.permutation u.n).list.put (u.generators S)

theorem decode {f : α → Pair} (w : Word Γ (fun i => (f i).received S)) :
    Word Γ (fun i => (f i).hit S) ∧ Word Γ (fun i => (f i).groupWord S) := by
  obtain ⟨a,b⟩ := readPair w
  have n := (read (f := f) a).size
  let p := fun i => MonoidHom.id (Maps (f i).n)
  let v := fun i => (f i).answer S
  obtain ⟨l,z⟩ := Solvable.parts p v n b
  have r := Solvable.absent p v b
  constructor
  · apply (Word.iteEq r (Num.const Γ 1) (Word.bit Γ false) ((Word.bit Γ true).append z)).congr
    intro i
    change (if bit (v i = none) = 1 then _ else _) =
      (Codec.answer (f i).n).put ((v i).map GeneratorCoset.rep)
    dsimp only
    cases v i with
    | none => rw [ite_eq_left (bit_true rfl)]; rfl
    | some z => rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none z))]; rfl
  · exact l.congr (fun i => by simp [groupWord,generators,p,v])

theorem receive (h : SubsetProgram 20 S) (k : ℕ) :
    Routine k Pair.t input (received S) :=
  (run h (k+1)).call input (fun _ w => w) (fun _ w => w)

end Pair

def encode (t k : ℕ) (w : Bits) := Codec.nat.put t ++ (Codec.nat.put k ++ w)

namespace Problem

variable (q : Problem)

def input := encode q.t q.k q.data.word
def width := span q.data.order q.k
def padded := Codec.nat.put q.width ++ q.input

structure Known (Γ : Context α) (f : α → Problem) : Prop where
  state : Groups.Input.Known Γ (fun i => (f i).data)
  threshold : Num Γ (fun i => (f i).t)
  length : Num Γ (fun i => (f i).k)
  width : Num Γ (fun i => (f i).width)

variable {f : α → Problem}

theorem read (w : Word Γ (fun i => (f i).padded)) : Known Γ f := by
  obtain ⟨a,w⟩ := readNat w
  obtain ⟨b,w⟩ := readNat w
  obtain ⟨c,w⟩ := readNat w
  exact ⟨Groups.Input.read w,b,c,a⟩

theorem Known.left (v : Known Γ f) : Pair.Visible Γ (fun i => (f i).left) := by
  have a := v.state.r
  exact ⟨a,v.threshold,v.length,
    Affine.Principal.Grade.power (a.add (.const _ 1)) v.length v.width
      (fun _ => Nat.succ_pos _) (fun i => Nat.pow_le_pow_left
        (Nat.add_le_add_right (le_max_left ..) 1) _),v.state.A,v.state.A⟩

theorem Known.right (v : Known Γ f) : Pair.Visible Γ (fun i => (f i).right) := by
  have a := v.state.s
  exact ⟨a,v.threshold,v.length,
    Affine.Principal.Grade.power (a.add (.const _ 1)) v.length v.width
      (fun _ => Nat.succ_pos _) (fun i => Nat.pow_le_pow_left
        (Nat.add_le_add_right (le_max_right ..) 1) _),v.state.B,v.state.B⟩

def compare (i : Subtype equal) := i.val.across i.property

theorem transport (i : Subtype equal) :
    board (compare i).H.Adj = board i.val.data.H.Adj := by
  rcases i with ⟨⟨⟨r,s,G,H,x,y,hx,hy⟩,t,k,b⟩,e⟩
  change r = s at e
  subst s
  rfl

theorem send : Transform (fun i : Subtype equal => i.val.padded) (fun i => (compare i).input) := by
  intro α Γ g w
  have a := read (f := fun i => (g i).val) w
  have l := a.left
  exact Pair.Visible.write (f := fun i => compare (g i))
    ⟨l.size,l.threshold,l.length,l.width,l.left,
      Word.congr a.state.B (fun i => (transport (g i)).symm)⟩

def firstWord (S : CoprimeSolver) :=
  (bijection q.data.r q.data.s).option.put (q.witness S)

theorem same (i : Subtype equal) (S : CoprimeSolver) :
    (compare i).hit S = i.val.firstWord S := by
  rcases i with ⟨⟨⟨r,s,G,H,x,y,hx,hy⟩,t,k,b⟩,e⟩
  change r = s at e
  subst s
  rw [firstWord,witness,dite_eq_left (show r = r from rfl)]
  simp only [bijection_self]
  rfl

theorem cross (h : SubsetProgram 20 S) (k : ℕ) :
    Routine k Problem.t padded (fun q => q.firstWord S) := by
  have test : Condition padded equal := by
    intro α Γ f w
    have v := (read (f := f) w).state
    exact Truth.num v.r v.s
  apply Routine.branch equal test
  · have a : Routine k Pair.t Pair.input (Pair.hit S) :=
      (Pair.receive h k).post fun e w => (Pair.decode (S := S) (f := e) w).1
    exact ((a.pull compare).pre send).congr fun i => same i S
  · apply Routine.poly
    intro α Γ g _
    apply (Word.bit _ false).congr
    intro i
    change [false] = (g i).val.firstWord S
    rw [firstWord,witness,dite_eq_right (g i).property]
    rfl

def output (S : CoprimeSolver) := (GIE.reply q.data.r q.data.s).put (q.answer S)

theorem run (h : SubsetProgram 20 S) (k : ℕ) :
    Routine k Problem.t padded (fun q => q.output S) := by
  have a : Routine (k+2) Pair.t Pair.input (Pair.groupWord S) :=
    (Pair.receive h (k+2)).post fun e w => (Pair.decode (S := S) (f := e) w).2
  have l := (a.pull left).pre (x := padded) fun g w => (read (f := g) w).left.write
  have r := (a.pull right).pre (x := padded) fun g w => (read (f := g) w).right.write
  exact (cross h (k+1)).concat (l.concat r)

end Problem
end GIE.Anchors
