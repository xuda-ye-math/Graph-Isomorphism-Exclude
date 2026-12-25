module

public import GIE.Arrays.Index
public import GIE.Closure.Iteration

@[expose] public section

/-! # Boolean reachability on a masked graph -/

noncomputable section
namespace GIE.Arrays

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

open GIE.Closure

section
variable {V : Type}

def trim (E P : Relation V) (x y : V) := P x y ∧ ∀ z, E z y → P x z

def missed (E : Relation V) := rounds (trim E) (fun x y => x ≠ y)

theorem path_iff [Finite V] (E : Relation V) (x y : V) :
    Relation.ReflTransGen E x y ↔ ¬missed E (Nat.card (V × V)) x y := by
  let k := Nat.card (V × V)
  have eq : trim E (missed E k) = missed E k :=
    fixed (fun _ _ _ h => h.1) _ le_rfl
  have a (i) : missed E i x x → False := by
    induction i with
    | zero => exact fun h => h rfl
    | succ i h => exact fun w => h w.1
  constructor
  · intro h
    induction h with
    | refl => exact a k
    | tail _ w ih =>
      intro z
      change missed E k _ _ at z
      rw [← eq] at z
      exact ih (z.2 _ w)
  · suffices ∀ i, ¬ missed E i x y → Relation.ReflTransGen E x y from this k
    intro i
    induction i generalizing y with
    | zero =>
      intro z
      have h : x = y := not_not.mp z
      exact h ▸ Relation.ReflTransGen.refl
    | succ i ih =>
      intro z
      by_cases r : missed E i x y
      · have l : ¬∀ u, E u y → missed E i x u := fun f => z ⟨r,f⟩
        push Not at l
        obtain ⟨u,a,b⟩ := l
        exact (ih u b).tail a
      · exact ih y r
end

variable {E P : ∀ i, Relation (Fin (n i))}

theorem Board.neg (h : Board Γ P) (hn : Num Γ n) :
    Board Γ (fun i x y => ¬ P i x y) := by
  apply Board.make hn hn
  exact (((h.lift n).lift (next n)).get (x := fun z => z.1.2) (y := Sigma.snd)
    (ix Γ n) (iy Γ n)).neg

theorem Board.trim (a : Board Γ E) (r : Board Γ P) (hn : Num Γ n) :
    Board Γ (fun i => Arrays.trim (E i) (P i)) := by
  apply Board.make hn hn
  let u := next (next n)
  let R := (r.lift n).lift (next n)
  have f := Num.finIndex (Context2 Γ n) u
  have g := (((a.lift n).lift (next n)).lift u).get
    (x := Sigma.snd) (y := fun z => z.1.2) f ((iy Γ n).liftFin u)
  have t := (R.lift u).get (x := fun z => z.1.1.2) (y := Sigma.snd) ((ix Γ n).liftFin u) f
  exact (R.get (x := fun z => z.1.2) (y := Sigma.snd) (ix Γ n) (iy Γ n)).both
    (Truth.all (n := u) (F := fun z k => E z.1.1 k z.2 → P z.1.1 z.1.2 k)
      ((hn.liftFin n).liftFin (next n)) (g.imp t))

theorem Board.paths (h : Board Γ E) (hn : Num Γ n) :
    Board Γ (fun i => Relation.ReflTransGen (E i)) := by
  have z : Board Γ (fun i => missed (E i) 0) := by
    apply Board.make hn hn
    exact (Truth.same (x := fun z : Pos (next n) => z.1.2) (y := Sigma.snd)
      (ix Γ n) (iy Γ n)).neg
  let d i := Nat.card (Fin (n i) × Fin (n i))
  have hd : Num Γ d := (hn.mul hn).congr fun _ => by simp [d]
  have b : Board Γ (fun i => missed (E i) (d i)) := by
    let v i j := board (missed (E i) j)
    refine Word.iterateFin (v := v) z hd ?_ (extent_num hn (extent_num hn (.const _ 2)))
      (fun _ _ _ => Board.size _)
    let x := fun z : Pos d => v z.1 z.2.val
    let Δ := (Γ.bindFin d).adjoin x
    have r : Board Δ (fun z => missed (E z.1) z.2.val) := Word.input Δ none
    have l : Num Δ (fun z => n z.1) := Word.pull (hn.liftFin d).ones id some (fun _ _ => rfl)
    exact ((h.lift d).adjoin x).trim r l
  have e (i) : Relation.ReflTransGen (E i) = fun x y => ¬missed (E i) (d i) x y :=
    funext fun x => funext fun y => propext (path_iff _ x y)
  simp only [e]
  exact b.neg hn

end GIE.Arrays
