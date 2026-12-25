module

public import GIE.Tuples.Encode
public import GIE.Nested.Program

@[expose] public section

/-! # A uniform marked tuple procedure, with lengths and action tables on the wire -/

noncomputable section
namespace GIE.Tuples

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u k c : ℕ}

open GI.RAM.First.Quartic.Inflation GIE.Machine

structure Request where
  v : ℕ
  t : ℕ
  u : ℕ
  c : ℕ
  k : ℕ
  G : Type
  [group : Group G]
  [decide : DecidableEq G]
  D : Acting G v t
  ρ : G →* Perm (Fin u)
  μ : G →* Perm (Fin c)
  X : Data c k u
  Y : Data c k u

attribute [instance] Request.group Request.decide

namespace Request

variable (q : Request)

def input :=
  Codec.nat.put q.k ++ (Codec.nat.put q.t ++ (Codec.nat.put q.v ++
    (Codec.nat.put q.u ++ (Codec.nat.put q.c ++
    pair ((Codec.permutation q.v).list.put (q.D.gens.map q.D.embedding))
    (pair ((Codec.permutation q.u).list.put (q.D.gens.map q.ρ))
    (pair ((Codec.permutation q.c).list.put (q.D.gens.map q.μ))
    (pair (records (word raw) q.X) (records (word raw) q.Y))))))))

def solutions := {a | carries (contents q.X) (contents q.Y) (action (q.μ a) (q.ρ a))}

def request : Nested.Request :=
  ⟨q.v,q.t,q.k*q.u,q.c,q.G,q.D,(expand q.k).comp q.ρ,q.μ,lower q.X,lower q.Y⟩

theorem correct : q.request.solutions = q.solutions :=
  Set.ext fun a => Tuples.exact q.X q.Y (q.μ a) (q.ρ a)

def solve (S : CoprimeSolver) : Fiber q.solutions (q.v*q.v) :=
  (q.request.solve S).ofEq q.correct

def output (S : CoprimeSolver) := Solvable.reply q.D.embedding (q.solve S).answer

variable {α : Type} {Γ : Context α} {x : α → Request}

structure Visible (Γ : Context α) (x : α → Request) : Prop where
  group : Present Γ (fun i => (x i).D)
  size : Num Γ (fun i => (x i).u)
  marks : Num Γ (fun i => (x i).c)
  width : Num Γ (fun i => (x i).k)
  letters : PermList Γ (fun i => (x i).D.gens.map (x i).ρ)
  markers : PermList Γ (fun i => (x i).D.gens.map (x i).μ)
  left : Given Γ (fun i => (x i).X)
  right : Given Γ (fun i => (x i).Y)

theorem visible (w : Word Γ (fun i => (x i).input)) : Visible Γ x := by
  obtain ⟨hk,y⟩ := readNat w
  obtain ⟨ht,y⟩ := readNat y
  obtain ⟨hv,y⟩ := readNat y
  obtain ⟨hu,y⟩ := readNat y
  obtain ⟨hc,y⟩ := readNat y
  obtain ⟨hd,y⟩ := readPair y
  obtain ⟨hp,y⟩ := readPair y
  obtain ⟨hm,y⟩ := readPair y
  obtain ⟨ha,hb⟩ := readPair y
  exact ⟨⟨ht,hv,hd⟩,hu,hc,hk,hp,hm,ha,hb⟩

theorem Visible.write (h : Visible Γ x) : Word Γ (fun i => (x i).input) :=
  h.width.put.append (h.group.param.put.append (h.group.degree.put.append
    (h.size.put.append (h.marks.put.append (writePair h.group.perms
      (writePair h.letters (writePair h.markers (writePair h.left h.right))))))))

theorem ask (h : Visible Γ x) : Word Γ (fun i => (x i).request.input) := by
  let n i := (x i).D.gens.length
  have a := mapped_entry (fun i => (x i).D.gens) (fun i => (x i).ρ) h.letters h.size
  have e := expand_word (h.size.liftFin n) (h.width.liftFin n) a
  have b := Atom.Probe.mapTables (l := fun i => (x i).D.gens)
    (fun i g => expand (x i).k ((x i).ρ g)) h.group.count e
  exact Nested.Visible.write (q := fun i => (x i).request)
    ⟨h.group,h.width.mul h.size,h.marks,b,h.markers,lower_word h.size h.width h.marks h.left,
      lower_word h.size h.width h.marks h.right⟩

theorem routine {d : ℕ} {S : CoprimeSolver} (h : Nested.Provider (d+1) S) :
    Routine d Request.t input (fun q => q.output S) :=
  ((Nested.routine h).pull request).pre fun f w => ask (visible (x := f) w)

end Request

end GIE.Tuples
