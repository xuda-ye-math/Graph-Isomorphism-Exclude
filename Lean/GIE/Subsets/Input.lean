module

public import GIE.Columns.Four
public import GIE.Columns.Two
public import GIE.Backend.Second

@[expose] public section

/-! # The subset request supplies the two actions on matching generators -/

noncomputable section
namespace GIE.Subsets

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Labels GI.RAM.First.Quartic.Inflation GI.FiniteAlgebra
open GIE.Columns GIE.Transport GIE.Vectors GIE.Machine

structure Request where
  v : ℕ
  t : ℕ
  u : ℕ
  G : Type
  [group : Group G]
  [decide : DecidableEq G]
  D : Acting G v t
  ρ : G →* Equiv.Perm (Fin u)
  A : Support u
  B : Support u

attribute [instance] Request.group Request.decide

namespace Request
variable (q : Request)

def input :=
  Codec.nat.put q.t ++ (Codec.nat.put q.v ++ (Codec.nat.put q.u ++
    pair ((Codec.permutation q.v).list.put (q.D.gens.map q.D.embedding))
    (pair ((Codec.permutation q.u).list.put (q.D.gens.map q.ρ)) (pair (code q.A.names) (code q.B.names)))))

def solutions := {g | move q.A.family (q.ρ g) = q.B.family}

/-- The equality fixes the exact search order. Keeping the selected
natural abstract prevents arithmetic reduction of an entire sieve. -/
theorem number : ∃ n : ℕ, n = fieldPrime q.v q.A q.B := ⟨_,rfl⟩

def p := q.number.choose

theorem prime_eq : q.p = fieldPrime q.v q.A q.B := q.number.choose_spec

theorem valid : acceptable q.v q.A q.B q.p := q.prime_eq.symm ▸ good q.v q.A q.B

instance prime : Fact q.p.Prime := q.valid.choose

theorem ok : Sieve q.v q.A.family q.B.family q.p := q.valid.choose_spec

def solve (S : CoprimeSolver) : Fiber q.solutions (q.v*q.v) :=
  Transport.transport S q.D q.ρ q.A.family q.B.family q.ok

def reply (S : CoprimeSolver) := Solvable.reply q.D.embedding (q.solve S).answer

def start := Query.fromSpace q.D (q.D.coprime (Fact.out : q.p.Prime) q.ok.large)
  (two (ZMod q.p) q.u) (pairAction (ZMod q.p) q.ρ)
  (pairVector (ZMod q.p) q.A.family) (pairVector (ZMod q.p) q.B.family)

end Request

variable {α : Type} {Γ : Context α} {x : α → Request}

structure Read (Γ : Context α) (x : α → Request) : Prop where
  group : Present Γ (fun i => (x i).D)
  size : Num Γ (fun i => (x i).u)
  positions : PermList Γ (fun i => (x i).D.gens.map (x i).ρ)
  left : Listed Γ (fun i => (x i).A)
  right : Listed Γ (fun i => (x i).B)

theorem read (w : Word Γ (fun i => (x i).input)) : Read Γ x := by
  obtain ⟨ht,y⟩ := readNat w
  obtain ⟨hv,y⟩ := readNat y
  obtain ⟨hu,y⟩ := readNat y
  obtain ⟨hd,y⟩ := readPair y
  obtain ⟨hp,y⟩ := readPair y
  obtain ⟨ha,hb⟩ := readPair y
  exact ⟨⟨ht,hv,hd⟩,hu,hp,ha,hb⟩

namespace Read

variable (h : Read Γ x)
include h

theorem write : Word Γ (fun i => (x i).input) :=
  h.group.param.put.append (h.group.degree.put.append (h.size.put.append
    (writePair h.group.perms (writePair h.positions (writePair h.left h.right)))))

theorem reindex {β : Type} (f : β → α) : Read (Γ.reindex f) (fun i => x (f i)) :=
  read (h.write.reindex f)

theorem liftFin (n : α → ℕ) : Read (Γ.bindFin n) (fun i => x i.1) :=
  read (h.write.liftFin n)

theorem prime : Num Γ (fun i => (x i).p) :=
  (find_prime (A := fun i => (x i).A) (B := fun i => (x i).B) h.group.degree h.size h.left h.right).congr
    fun i => (x i).prime_eq.symm

theorem start : Word Γ (fun i => (x i).start.input) := by
  let n i := (x i).D.gens.length
  have a := h.size.add (Num.const Γ 1)
  have e := mapped_entry (fun i => (x i).D.gens) (fun i => (x i).ρ) h.positions h.size
  have w := pair_image (Γ := Γ.bindFin n) (G := fun z => (x z.1).G)
    (p := fun z => (x z.1).p) (u := fun z => (x z.1).u)
    (fun z => (x z.1).ρ) (fun z => (x z.1).D.gens.get z.2) (h.prime.liftFin n)
    (h.size.liftFin n) e
  have packet := write_query (Γ := Γ) (v := fun i => (x i).v) (t := fun i => (x i).t)
    (p := fun i => (x i).p) (G := fun i => (x i).G)
    (V := fun i => Transport.Pairs (Fin (x i).u) → ZMod (x i).p)
    (fun i => two (ZMod (x i).p) (x i).u) (fun i => (x i).D)
    (fun i => (x i).D.coprime (Fact.out : (x i).p.Prime) (x i).ok.large)
    (fun i => pairAction (ZMod (x i).p) (x i).ρ)
    (fun i => pairVector (ZMod (x i).p) (x i).A.family)
    (fun i => pairVector (ZMod (x i).p) (x i).B.family) h.prime (a.mul a) h.group
    (pair_word (A := fun i => (x i).A) h.prime h.size h.left)
    (pair_word (A := fun i => (x i).B) h.prime h.size h.right) w
  exact packet

end Read

end GIE.Subsets
