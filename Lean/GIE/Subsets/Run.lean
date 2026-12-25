module

public import GIE.Subsets.Build
public import GIE.Backend.Shift

@[expose] public section

/-! # One paid vector call and a right translation of the returned coset -/

noncomputable section
namespace GIE.Subsets

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Labels GI.RAM.First.Quartic.Inflation GI.FiniteAlgebra
open GIE.Columns GIE.Transport GIE.Vectors GIE.Machine

abbrev VectorFunction := ∀ q : Query, Fiber q.solutions (q.s*q.s)

def service (P : VectorFunction) : CoprimeSolver :=
  ⟨fun D hp b a x y => P (Query.fromSpace D hp b a x y)⟩

abbrev VectorProgram (P : VectorFunction) (k : ℕ) :=
  Routine k Query.d Query.input (fun q => Solvable.reply q.act (P q).answer)

theorem place_word {α : Type} {Γ : Context α} {G H : α → Type}
    [∀ i, Group (G i)] [∀ i, Group (H i)] {v : α → ℕ}
    (u : ∀ i, G i →* Equiv.Perm (Fin (v i))) (f : ∀ i, H i →* G i)
    (w : ∀ i, G i) (z : ∀ i, Option (GeneratorCoset (H i))) (hv : Num Γ v)
    (hw : Scan.Table Γ (fun i => u i (w i)))
    (hz : Word Γ (fun i => Solvable.reply ((u i).comp (f i)) (z i))) :
    Word Γ (fun i => Solvable.reply (u i) ((z i).map (Fiber.place (f i) (w i)))) := by
  have hid : Scan.Table Γ (fun i => u i 1) :=
    Word.congr (Scan.Table.identity hv) fun i => congrArg (Codec.permutation _).put (map_one _).symm
  apply (Cells.shift_word u f (fun _ => 1) w z hv hid hw hz).congr
  intro i
  have e : Cells.shift (f i) 1 (w i) = Fiber.place (f i) (w i) := by
    funext a
    simp [Cells.shift,Fiber.place]
  rw [e]

variable {P : VectorFunction} {k : ℕ}

theorem live_program (h : VectorProgram P (k+1)) :
    Routine k (fun y : Live => y.q.t) Live.input (fun y => y.update (service P)) := by
  have a : Routine k (fun y : Live => y.q.t) Live.input
      (fun y => pair y.input (Solvable.reply y.data.embedding (P y.query).answer)) :=
    (Routine.pull h Live.query).call Live.input (fun _ w => w)
      (fun f w => (active (y := f) w).query)
  apply a.post
  intro α Γ f w
  obtain ⟨r,c⟩ := readPair w
  have d := active (y := f) r
  have b := place_word (Γ := Γ) (G := fun i => (f i).q.G) (H := fun i => (f i).H)
    (v := fun i => (f i).q.v)
    (fun i => (f i).q.D.embedding) (fun i => (f i).H.subtype)
    (fun i => (f i).z.rep) (fun i => (P (f i).query).answer) d.original.group.degree d.rep c
  exact b

end GIE.Subsets
