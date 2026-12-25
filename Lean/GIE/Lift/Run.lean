module

public import GIE.Lift.Matrix
public import GIE.Machine.Init

@[expose] public section

/-! # A quadratic number of rounds with compressed states -/

noncomputable section
namespace GIE.Lift

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Occurrences GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}

open GIE.Closure

namespace Expansion

def input (u : Expansion) :=
  Codec.nat.put u.n ++ (Codec.nat.put u.t ++ pair u.A.code (pair u.B.code (Candidate.word u.seed)))

structure Visible (Γ : Context α) (u : α → Expansion) : Prop where
  size : Num Γ (fun i => (u i).n)
  degree : Num Γ (fun i => (u i).t)
  left : Scene.Visible Γ (fun i => (u i).A)
  right : Scene.Visible Γ (fun i => (u i).B)
  start : Word Γ (fun i => Candidate.word (u i).seed)

variable {u : α → Expansion}

theorem visible (w : Word Γ (fun i => (u i).input)) : Visible Γ u := by
  obtain ⟨a,w⟩ := readNat w
  obtain ⟨b,w⟩ := readNat w
  obtain ⟨c,w⟩ := readPair w
  obtain ⟨d,e⟩ := readPair w
  exact ⟨a,b,Scene.visible c,Scene.visible d,e⟩

theorem Visible.write (a : Visible Γ u) : Word Γ (fun i => (u i).input) :=
  a.size.put.append (a.degree.put.append (writePair a.left.write (writePair a.right.write a.start)))

theorem begin_word : Transform input (fun u => u.first.input) := by
  intro α Γ f w
  have h := visible (u := f) w
  exact Stage.pack (x := fun i => (f i).first) h.size h.degree (Num.const Γ 1) h.start
    (h.left.marks h.size) (h.right.marks h.size)

theorem Visible.step {s : ∀ i, Candidate.Pool (u i).n (u i).t} (a : Visible Γ u)
    (hd : Num Γ m) (w : Word Γ (fun i => Candidate.word (s i))) :
    Word Γ (fun i => ((u i).more (m i) (s i)).input) := by
  have p := execute a.size hd a.degree a.left.color a.left.arc a.left.seed
  have q := execute a.size hd a.degree a.right.color a.right.arc a.right.seed
  exact Stage.pack (x := fun i => (u i).more (m i) (s i)) a.size a.degree
    (Scene.width_num a.size) w (Scene.encode a.size a.left.arc a.left.arc p)
      (Scene.encode a.size a.left.arc a.right.arc q)

def total (u : Expansion) := u.n*u.n

variable {d : ℕ} {S : CoprimeSolver}

theorem routine (h : Routine (d+1) Stage.t Stage.input (fun b => Candidate.word (b.output S))) :
    Routine d Expansion.t input (fun u => Candidate.word (u.output S)) := by
  let states (u : Expansion) (i : ℕ) := Candidate.word (u.state S i)
  have start : Routine (d+1) Expansion.t input (fun u => states u 0) :=
    ((h.pull first).pre begin_word).congr fun u => by simp only [states,state,Function.comp_apply]; rfl
  have cap : Count input (fun u => (u.n+2)^5) := by
    intro α Γ f w
    have x := (visible (u := f) w).size.add (Num.const _ 2)
    exact ((((x.mul x).mul x).mul x).mul x).congr fun _ => by simp [pow_succ]
  have len : Count input total := by
    intro α Γ f w
    have x := (visible (u := f) w).size
    exact x.mul x
  refine Routine.started (s := states) len start cap (fun u i _ => Candidate.cap (u.bounded S i)) ?_
  let q (z : Positions total) := z.1.more z.2.val (z.1.state S z.2.val)
  have a := h.pull q
  refine (a.congr (z := fun z => states z.1 (z.2.val+1)) ?_).pre ?_
  · intro z
    simp only [states,state,q,Function.comp_apply]; rfl
  · intro α Γ f w
    obtain ⟨i,x,v⟩ := readStage (a := fun i => (f i).1.input) (j := fun i => (f i).2.val)
      (b := fun i => states (f i).1 (f i).2.val) w
    exact (visible (u := fun i => (f i).1) x).step
      (s := fun i => (f i).1.state S (f i).2.val) i v

end Expansion

end GIE.Lift
