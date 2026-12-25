module

public import GIE.Tables.State

@[expose] public section

/-! # Starting at the empty depth and rebuilding every ordered cell -/

noncomputable section
namespace GIE.Tables

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Pieces GIE.Cores GIE.Closure Equiv GIE.Trees GIE.Lists

variable {u : Round} {d : ℕ}

open GIE.Records

def unitCell (b : ℕ) : Candidate.Result b := some ⟨[],1⟩

theorem unit_cell {n b : ℕ} {A B : Piece n}
    (a : ∀ x, ¬ A.inside x) (c : ∀ x, ¬ B.inside x) :
    answers (unitCell b) = A.maps B b := by
  have m : A.mark = fun _ => False := funext fun x => propext
    (iff_false_intro fun w => a x (A.sub _ w))
  have e : B.mark = fun _ => False := funext fun x => propext
    (iff_false_intro fun w => c x (B.sub _ w))
  ext v
  change v * (1 : Maps b)⁻¹ ∈ listGroup [] ↔ _
  simp only [inv_one,mul_one,listGroup,List.not_mem_nil,Set.ofPred_false,
    Subgroup.closure_empty,Subgroup.mem_bot]
  constructor
  · rintro rfl
    refine ⟨1,⟨fun x => iff_of_false (a _) (c _),?_,fun x h => (c x h).elim,
      fun x _ h _ => (c x h).elim⟩,?_⟩
    · rw [m,e]; exact fun _ => Iff.rfl
    · rw [m,e]; exact Shows.one _
  · rintro ⟨p,_,g⟩
    exact Perm.ext fun x => g.rest x (by simp [e,amount])

def Solved.base (u : Round) : Solved u u.n where
  data _ _ := unitCell u.b
  exact i j := unit_cell ((u.pass i.divNat).2 i.modNat) ((u.pass j.divNat).2 j.modNat)
  short _ _ z h := by cases h; exact Nat.zero_le _

def Solved.compare (a : Solved u (d+1)) (hd : d < u.n) (i j : Key u) : Compare where
  toTest := ⟨u.n,u.b,degree u.b,threshold u.lo,fits _,slot u d i,slot u d j⟩
  pos := u.pos
  m := size u
  left := folder u d i
  right := folder u d j
  a := (u.pass i.divNat).1 ⟨d,hd⟩ i.modNat
  c := (u.pass j.divNat).1 ⟨d,hd⟩ j.modNat
  T := a.index
  law := a.law
  readyA _ _ := trivial
  readyB _ _ := trivial
  data := a.lower i j

variable (L : Labels.Port) (R : CoprimeSolver) {l : ℕ} (S : Backend.Tables l)

def Solved.up (a : Solved u (d+1)) (hd : d < u.n) : Solved u d where
  data i j := (a.compare hd i j).answer L R S
  exact i j := (a.compare hd i j).exact L R S
  short i j := (a.compare hd i j).short L R S

end GIE.Tables
