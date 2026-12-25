module

public import Isomorphism.First.Quartic.Ordinary.Comparisons.Control

@[expose] public section

/-!
# A shared bilateral replay controller

The first projected coset is formed from the initial comparison result.
The second is formed from the pullback of the first answer. An empty
initial comparison issues no call, and an empty first answer suppresses
the second call. Only the computations on this path need to be priced.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.Tasks GI.Quartic.Large.Replay

structure Engine where
  compare : Block
  first : Pass
  second : Pass
  finish : Program
  A : ℕ
  b : ℕ

def Engine.bound (r : Engine) (N : ℕ) := r.A * N^r.b

def Engine.code (r : Engine) (k : ℕ) (exit : Block) : Block :=
  .seq (.seq (.seq (capture k r.compare) (r.first.code k exit)) (r.second.code k exit))
    (.basic r.finish)

def Engine.routine (r : Engine) (k : ℕ) (exit : Block) : Routine :=
  ⟨r.code k exit,189+287*r.A,r.b⟩

theorem Engine.price (r : Engine) (k : ℕ) (exit : Block) {N : ℕ} (hN : 1 ≤ N) :
    189 + 287 * r.bound N ≤ (r.routine k exit).fee N := by
  change 189 + 287 * (r.A * N^r.b) ≤ (189+287*r.A) * N^r.b
  rw [Nat.add_mul,Nat.mul_assoc 287]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hN)) _

structure Dialogue (A I : Type) where
  root : Bits
  state : Option A → Bits
  final : Option A → Bits
  first : A → I
  second : A → I
  request : I → Bits
  response : I → Bits
  restore : I → Option A

namespace Dialogue

variable {A I : Type} (D : Dialogue A I) (g : A → I) (z : Option A)

def stored := record (D.state z) D.root

def mark : Bits :=
  match z with
  | none => false :: D.stored none
  | some u => true :: D.request (g u)

def next := z.bind (fun u => D.restore (g u))

def log := (z.map g).toList

def path := log D.first z ++ log D.second (D.next D.first z)

def result := D.next D.second (D.next D.first z)

structure Step (s : Pass) (k d bound : ℕ) : Prop where
  length : (D.stored z).length ≤ bound
  select : Local k d s.probe (D.stored z) (D.mark g z) bound
  size : ∀ u, z = some u → (D.response (g u)).length ≤ bound
  pull : ∀ u, z = some u → Local k d s.pull (record (D.response (g u)) (D.stored z))
    (D.stored (D.restore (g u))) bound

structure Prepared (r : Engine) (k d N : ℕ) : Prop where
  input : D.root.length ≤ r.bound N
  initial : (D.state z).length ≤ r.bound N
  left : D.Step D.first z r.first k d (r.bound N)
  right : D.Step D.second (D.next D.first z) r.second k d (r.bound N)
  finish : Local k d r.finish (D.stored (D.result z)) (D.final (D.result z)) (r.bound N)

universe a b

variable {B : Branch.{a,b,0}} {Q : Type} {R : Q → Type}
    {W : Wire B R} {P : B.Program R} {f : ∀ z, R z} {x : B.Node} {k d : ℕ}
    {l : List (B.Child x)} {q : List Q} {s : Pass} {exit : Block} {limit bound N : ℕ}
    (visits : I → List (B.Child x)) (requests : I → List Q)

theorem step (h : D.Step g z s k d bound)
    (call : ∀ i ∈ log g z, Run W P f x k d exit (D.request i) (D.response i)
      (visits i) (requests i) (space limit bound) bound) :
    Run W P f x k d (s.code k exit) (D.stored z) (D.stored (D.next g z))
      ((log g z).flatMap visits) ((log g z).flatMap requests) limit (64+96*bound) := by
  cases z with
  | none => exact s.empty h.length h.select
  | some u =>
    have hh := s.nonempty h.length (h.size u rfl) h.select
      (call (g u) List.mem_cons_self) (h.pull u rfl)
    change Run _ _ _ _ _ _ _ _ _ (visits (g u) ++ []) (requests (g u) ++ []) _ _
    rw [List.append_nil,List.append_nil]
    exact hh

theorem run {r : Engine} (hN : 1 ≤ N) (h : D.Prepared z r k d N)
    (start : Run W P f x k d r.compare D.root (D.state z) l q (space limit D.root.length)
      (r.bound N))
    (call : ∀ i ∈ D.path z, Run W P f x k d exit (D.request i) (D.response i)
      (visits i) (requests i) (space limit (r.bound N)) (r.bound N)) :
    Run W P f x k d (r.routine k exit).code D.root (D.final (D.result z))
      (l ++ (D.path z).flatMap visits) (q ++ (D.path z).flatMap requests) limit
      ((r.routine k exit).fee N) := by
  have p := captured h.input h.initial start
  have a := D.step D.first z visits requests h.left
    (fun i hi => call i (List.mem_append_left _ hi))
  have b := D.step D.second (D.next D.first z) visits requests h.right
    (fun i hi => call i (List.mem_append_right _ hi))
  have e := decode (sequence (sequence p a) b) h.finish
  rw [path,List.flatMap_append,List.flatMap_append,← List.append_assoc,← List.append_assoc]
  exact e.weaken le_rfl (by have hu := r.price k exit hN; omega)

end Dialogue

end GI.Quartic.OrdinaryRAM.Regular.Comparison
