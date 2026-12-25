module

public import GIE.Pasting.Box

@[expose] public section

/-! # Wire data for every pair of boundary frames -/

noncomputable section
namespace GIE.Pasting

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Actions

namespace Box

def input (u : Box) :=
  Codec.nat.put u.t ++ (Codec.nat.put u.n ++ (Codec.nat.put u.m ++ (Codec.nat.put u.b ++
    pair ((Codec.permutation _).list.put (u.D.gens.map u.D.embedding))
    (pair ((Codec.permutation _).list.put (u.D.gens.map u.ρ))
      (pair (Arrays.code fun i => Arrays.board (u.P i)) (pair (Arrays.code fun i => Arrays.board (u.Q i))
        (Arrays.grid fun i j => Candidate.record (u.allowed i j))))))))

structure Visible (Γ : Context α) (x : α → Box) : Prop where
  group : Present Γ (fun i => (x i).D)
  width : Num Γ (fun i => (x i).b)
  count : Num Γ (fun i => (x i).m)
  actions : PermList Γ (fun i => (x i).D.gens.map (x i).ρ)
  left : View Γ (fun i j => Arrays.board ((x i).P j))
  right : View Γ (fun i j => Arrays.board ((x i).Q j))
  data : Grid Γ (fun i j k => Candidate.record ((x i).allowed j k))

variable {x : α → Box}

theorem visible (w : Word Γ (fun i => (x i).input)) : Visible Γ x := by
  obtain ⟨a,w⟩ := readNat w
  obtain ⟨b,w⟩ := readNat w
  obtain ⟨c,w⟩ := readNat w
  obtain ⟨d,w⟩ := readNat w
  obtain ⟨e,w⟩ := readPair w
  obtain ⟨h,w⟩ := readPair w
  obtain ⟨l,w⟩ := readPair w
  exact ⟨⟨a,b,e⟩,d,c,h,l,(readPair w).1,(readPair w).2⟩

theorem Visible.write (a : Visible Γ x) : Word Γ (fun i => (x i).input) :=
  a.group.param.put.append (a.group.degree.put.append (a.count.put.append
    (a.width.put.append (writePair a.group.perms (writePair a.actions (writePair a.left
      (writePair a.right a.data)))))))

abbrev Index := Pairs Box.m
def tape := indexed (indexed input Box.m) (fun z => z.1.m)
def pos (z : Index) := z.1.1.allowed z.1.2 z.2
def empty (z : Index) := pos z = none
def call (z : {z // ¬ empty z}) :=
  z.1.1.1.entry z.1.1.2 z.1.2 ((pos z.1).get (Option.ne_none_iff_isSome.mp z.2))

theorem load {f : α → Index} (w : Word Γ (fun i => tape (f i))) :
    Visible Γ (fun i => (f i).1.1) ∧ Num Γ (fun i => (f i).1.2.val) ∧
    Num Γ (fun i => (f i).2.val) ∧ Word Γ (fun i => Candidate.record (pos (f i))) := by
  obtain ⟨c,y⟩ := readNat w
  obtain ⟨b,a⟩ := readNat y
  have e := visible (x := fun i => (f i).1.1) a
  exact ⟨e,b,c,e.data.get (x := fun i => (f i).1.2) (y := fun i => (f i).2) b c⟩

theorem active {f : α → {z // ¬ empty z}} (w : Word Γ (fun i => tape (f i).val)) :
    Entry.Visible Γ (fun i => call (f i)) := by
  obtain ⟨a,b,c,e⟩ := load (f := fun i => (f i).val) w
  refine ⟨a.group,a.width,a.count,a.actions,b,c,a.left.get (j := fun i => (f i).1.1.2) b,
    a.right.get (j := fun i => (f i).1.2) c,?_⟩
  apply Candidate.read (z := fun i => (call (f i)).z) a.width
  exact e.congr fun i => congrArg Candidate.record (Option.some_get _).symm

end Box

end GIE.Pasting
