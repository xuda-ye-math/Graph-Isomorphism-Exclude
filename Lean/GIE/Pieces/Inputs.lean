module

public import GIE.Pieces.Select

@[expose] public section

/-! # Reading the two cuts, the directories and the lower table -/

noncomputable section
namespace GIE.Pieces.Query

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Boundary
open GIE.Lists

variable {f : α → Query}

structure Visible (Γ : Context α) (f : α → Query) : Prop where
  degree : Num Γ (fun i => (f i).t)
  width : Num Γ (fun i => (f i).b)
  left : Cut.Known Γ (fun i => (f i).A)
  right : Cut.Known Γ (fun i => (f i).B)
  p : Cut.Known.Names Γ (fun i => (f i).left)
  q : Cut.Known.Names Γ (fun i => (f i).right)
  data : Index.Visible Γ (fun i => (f i).T)

theorem Visible.count (h : Visible Γ f) : Num Γ (fun i => (f i).m) :=
  View.order h.data.used

theorem Visible.job {z : ∀ i, Candidate.Pool (f i).n (f i).t}
    (h : Visible Γ f) (hz : Word Γ (fun i => Candidate.word (z i))) :
    Word Γ (fun i => ((f i).job (z i)).input) :=
  Job.Visible.write (f := fun i => (f i).job (z i))
    ⟨Lift.Stage.pack (x := fun i => ((f i).job (z i)).q)
      h.left.order h.degree (.const _ 3) hz h.left.labels h.right.labels,
      h.count,h.width,h.data,h.left.frames h.width,h.right.frames h.width,
      h.left.all (d := fun i => (f i).left) h.p h.count,
      h.right.all (d := fun i => (f i).right) h.q h.count⟩

variable {ι : Type} {x : ι → Bits} {u : ι → Query}

def Load (x : ι → Bits) (u : ι → Query) :=
  ∀ {α : Type} {Γ : Context α} (e : α → ι),
    Word Γ (fun i => x (e i)) → Visible Γ (fun i => u (e i))

theorem Load.index (h : Load x u) (r : ι → ℕ) :
    Load (indexed x r) (fun z => u z.1) :=
  fun e w => h (fun i => (e i).1) (readNat w).2

/-- A trial changes the seed coset, never the two boundary lists. -/
def batches (u : Query) := (u.job none).batches

theorem same_batches (u : Query) (z : Candidate.Pool u.n u.t) :
    (u.job z).batches = u.batches := rfl

def cost (L : Port) (D : Schedule L) (u : Query) := D.cost u.t u.b u.batches

variable {r : ι → ℕ} {d j l : ℕ} (L : Port) (D : Schedule L) (S : Backend.Tables l) {R : CoprimeSolver}

theorem trial (h : SubsetProgram 20 R)
    (a : Load x u) {z : ∀ i, Candidate.Pool (u i).n (u i).t}
    (s : Routine j (fun i => cost L D (u i)) x (fun i => Candidate.word (z i))) :
    Routine d (fun i => cost L D (u i)) x
      (fun i => Candidate.record ((u i).image L R S (z i)).result) := by
  have g := ((Job.routine (d := d+1) L D S h).pull (fun i => (u i).job (z i)))
  have v : Routine (d+1) (fun i => cost L D (u i)) x (fun i => ((u i).job (z i)).input) := by
    refine ((s.reserve (d+2)).call x (Transform.refl _) (Transform.refl _)).post ?_
    intro α Γ e w
    exact (a e (readPair w).1).job (z := fun i => z (e i)) (readPair w).2
  refine ((v.trans g).call x (Transform.refl _) (Transform.refl _)).post ?_
  intro α Γ e w
  have t := a e (readPair w).1
  exact Image.word (f := fun i => (u (e i)).image L R S (z (e i))) t.left.order t.width
    t.left.piece.mark t.right.piece.mark (readPair w).2

theorem routine (h : SubsetProgram 20 R) (a : Load x u) (hr : Count x r)
    (pools : ∀ i, Fin (r i) → Candidate.Pool (u i).n (u i).t)
    (s : Routine j (fun z : Positions r => cost L D (u z.1)) (indexed x r)
      (fun z => Candidate.word (pools z.1 z.2))) :
    Routine d (fun i => cost L D (u i)) x
      (fun i => Candidate.record ((u i).answer L R S (pools i))) := by
  let v i k := ((u i).image L R S (pools i k)).result
  have t : Routine (d+1) (fun i => cost L D (u i)) x
      (fun i => Arrays.code (fun k => Candidate.record (v i k))) :=
    Routine.view (j := 0) (m := r) (d := fun i => cost L D (u i)) (x := x)
      (f := fun i k => Candidate.record (v i k)) hr
      (trial (u := fun z => u z.1) (x := indexed x r) (d := 0) L D S h (a.index r) (z := fun z => pools z.1 z.2) s)
  refine (t.call x (Transform.refl _) (Transform.refl _)).post ?_
  intro α Γ e w
  have c := (readPair w).1
  exact unite_word (n := fun i => (u (e i)).b) (m := fun i => r (e i)) (a := fun i => v (e i)) (a e c).width (hr e c) (readPair w).2

end GIE.Pieces.Query
