module

public import GIE.Pieces.Query

@[expose] public section

/-! # Every marked isomorphism survives and every returned map extends -/

noncomputable section
namespace GIE.Pieces

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Closure Equiv

variable {n b m : ℕ}

open Cut GIE.Lists GIE.Pasting GIE.Records

namespace Query

variable (u : Query) (L : Labels.Port) (R : CoprimeSolver)
  {l : ℕ} (S : Backend.Tables l) (z : Candidate.Pool u.n u.t)
  {p q : Maps u.n} {v : Maps u.b}

def result := ((u.job z).trial L).run R S

theorem sound (h : p ∈ answers (u.result L R S z)) :
    Nonempty (Patch u.A u.B p) := by
  obtain ⟨_,e,f⟩ := ((u.job z).trial L).sound R S h
  have a (j : Fin u.n) : Related u.A u.B p (e j) j := related (f j).1
  exact patch (base_of_rows e a) e (fun j => (a j).first) (fun j _ => (a j).rim)
    (fun j hj => u.match_cell L z ((a j).first.mpr hj) hj (f j).2)

theorem complete (h : Transport u.A u.B q) (g : ∀ x, u.B.core x → p x = q x)
    (a : p ∈ Candidate.members z) : p ∈ answers (u.result L R S z) :=
  ((u.job z).trial L).complete R S ⟨a,h.same g,fun _ _ e => u.covered L z h g (related e)⟩

def image : Boundary.Image u.n u.b where
  left := u.A.piece.mark
  right := u.B.piece.mark
  bound := u.width
  source := u.result L R S z
  good _ h := (u.sound L R S z h).elim fun a => a.base.mark

theorem lift (h : v ∈ answers (u.image L R S z).result) :
    v ∈ u.A.piece.maps u.B.piece u.b := by
  obtain ⟨p,w,d⟩ := (u.image L R S z).exact.mp h
  obtain ⟨a⟩ := u.sound L R S z w
  obtain ⟨q,y,c⟩ := a.paste
  exact ⟨q,y,adjust d y.mark (fun x b => (c x (u.B.seed x b)).symm)⟩

theorem project (h : Transport u.A u.B q) (g : ∀ x, u.B.core x → p x = q x)
    (a : p ∈ Candidate.members z) (s : Shows u.A.piece.mark u.B.piece.mark q v) :
    v ∈ answers (u.image L R S z).result :=
  (u.image L R S z).exact.mpr ⟨p,u.complete L R S z h g a,adjust s (h.base g).mark
    (fun x b => (g x (u.B.seed x b)).symm)⟩

variable {r : ℕ} (pools : Fin r → Candidate.Pool u.n u.t)

def Covers := ∀ p, u.A.piece.Iso u.B.piece p →
  MapsTo u.A.core u.B.core p ∧ ∃ j, ∃ q ∈ Candidate.members (pools j),
    ∀ x, u.B.core x → q x = p x

def answer := unite fun i => (u.image L R S (pools i)).result

theorem short : Short (u.answer L R S pools) := compact_short _

theorem exact (h : u.Covers pools) :
    answers (u.answer L R S pools) = u.A.piece.maps u.B.piece u.b := by
  apply unite_exact _ _ (Piece.closed ..)
  intro v
  constructor
  · rintro ⟨p,i,s⟩
    obtain ⟨m,j,q,a,g⟩ := h p i
    exact ⟨j,u.project L R S _ ⟨i,m⟩ g a s⟩
  · rintro ⟨j,z⟩
    exact u.lift L R S _ z

end Query

end GIE.Pieces
