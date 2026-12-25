module

public import GIE.Hypergraph.Pairs

@[expose] public section

/-! # Building the explicit symmetric group and incidence tables -/

noncomputable section
namespace GIE.Hypergraph

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted GI.RAM.First.Quartic.Inflation
open GIE.Machine GI.FiniteAlgebra.Transport

open GI.RAM.First.Quartic.Inflation.Affine.ShortDomain (swaps)

def Side.word (x : Side) := Codec.nat.put x.n ++ records roster x.X

def input (q : Instance) := pair q.1.word q.2.word

def Same.payload (q : Same) := input q.sides

variable {α : Type} {Γ : Context α} {x : α → Side} {q : α → Same}

theorem readSide (h : Word Γ (fun i => (x i).word)) :
    Num Γ (fun i => (x i).n) ∧ Wire.Records Γ (fun _ => roster) (fun i => (x i).X) :=
  readNat h

theorem writeRows (h : Word Γ (fun i => (x i).word)) :
    Records.Given Γ (fun i => rows (x i).X) := by
  have a := (readSide (x := x) h).2
  exact a.map (B := fun i => Row (x i).n) (g := fun _ => Weighted.word roster)
    (fun _ e => ⟨e,[],1⟩) (writePair a.entries
      (Word.const _ (pair [] (Binary.code 1))))

theorem readSize (h : Word Γ (fun i => (q i).payload)) : Num Γ (fun i => (q i).n) :=
  (readSide (x := fun i => (q i).sides.1) (readPair h).1).1

theorem ask : Transform Same.payload (fun q => (query q.X q.Y).input) := by
  intro α Γ e w
  obtain ⟨a,b⟩ := readPair w
  have hn := readSize (q := e) w
  have ht : Num Γ (fun i => max 5 (e i).n) :=
    ((hn.sub (.const Γ 5)).add (.const Γ 5)).congr (fun _ => by omega)
  have hp : PermList Γ (fun i => (Tables.swaps (e i).n).map (MonoidHom.id _)) :=
    Word.congr (swaps hn) fun i => by simp
  exact Rows.Visible.write (x := fun i => query (e i).X (e i).Y)
    ⟨⟨ht,hn,hp⟩,hn,hp,writeRows (x := fun i => (e i).sides.1) a,
      writeRows (x := fun i => (e i).sides.2) b⟩

def Same.written (S : CoprimeSolver) (q : Same) :=
  Solvable.reply (MonoidHom.id (Perm (Fin q.n))) (q.result S)

abbrev Service (k : ℕ) (S : CoprimeSolver) :=
  Routine k (fun q => max 5 q.n) Same.payload (Same.written S)

theorem service {k : ℕ} {S : CoprimeSolver}
    (h : Routine k Rows.t Rows.input (fun q => q.output S)) : Service k S :=
  (h.pull (fun q : Same => query q.X q.Y)).pre ask

theorem same_order : Condition input equalOrder := by
  intro α Γ e w
  obtain ⟨a,b⟩ := readPair w
  exact bit_eq_num (readSide (x := fun i => (e i).1) a).1
    (readSide (x := fun i => (e i).2) b).1

end GIE.Hypergraph
