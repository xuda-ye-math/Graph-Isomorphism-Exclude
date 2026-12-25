module

public import GIMachine.First.Labels.Transform
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-!
# Bounded traces of a uniform word transformation

A witness contains the state at every time. Each adjacent pair is an
instance of a single transformation. Only the initial state, the clock
and a uniform space bound are needed as input to the loop.
-/

noncomputable section

namespace GI.RAM.First.Quartic.LabelScheme.Tree

open Formula First.Labels

universe u

variable {δ : Type u}

structure Action (δ : Type u) where
  src : δ → Bits
  dst : δ → Bits

def Path (p : Action δ) (x y : Bits) (n b : ℕ) :=
  ∃ v : ℕ → Bits, v 0 = x ∧ v n = y ∧
    (∀ j, j < n → ∃ i, v j = p.src i ∧ v (j+1) = p.dst i) ∧
    ∀ j, j ≤ n → (v j).length ≤ b

namespace Path

variable {p : Action δ} {x y z : Bits} {n m b c : ℕ}

theorem one (i : δ) (hx : (p.src i).length ≤ b) (hy : (p.dst i).length ≤ b) :
    Path p (p.src i) (p.dst i) 1 b := by
  refine ⟨fun j => if j = 0 then p.src i else p.dst i,rfl,rfl,?_,?_⟩
  · intro j hj
    have : j = 0 := by omega
    subst j
    exact ⟨i,rfl,rfl⟩
  · intro j _
    dsimp only
    split
    · exact hx
    · exact hy

theorem raise (h : Path p x y n b) (le : b ≤ c) : Path p x y n c := by
  obtain ⟨v,hs,ht,he,hv⟩ := h
  exact ⟨v,hs,ht,he,fun j hj => (hv j hj).trans le⟩

theorem bounds (h : Path p x y n b) : x.length ≤ b ∧ y.length ≤ b := by
  obtain ⟨v,rfl,rfl,_,hv⟩ := h
  exact ⟨hv _ (Nat.zero_le _),hv n le_rfl⟩

theorem append (h : Path p x y n b) (k : Path p y z m b) : Path p x z (n+m) b := by
  obtain ⟨v,vs,vt,ve,vb⟩ := h
  obtain ⟨w,ws,wt,we,wb⟩ := k
  let f := fun j => if j ≤ n then v j else w (j-n)
  have left (i : ℕ) (hi : i ≤ n) : f i = v i := ite_eq_left hi
  have right (i : ℕ) (hi : n ≤ i) : f i = w (i-n) := by
    by_cases he : i = n
    · subst i
      rw [left _ le_rfl,Nat.sub_self,vt,ws]
    exact ite_eq_right (by omega)
  refine ⟨f,(left _ (Nat.zero_le _)).trans vs,?_,?_,?_⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left,wt]
  · intro j hj
    by_cases hl : j < n
    · rw [left _ hl.le,left _ hl]
      exact ve _ hl
    rw [right _ (by omega),right _ (by omega),show j+1-n = j-n+1 by omega]
    exact we _ (by omega)
  · intro j hj
    by_cases hl : j ≤ n
    · rw [left _ hl]
      exact vb _ hl
    rw [right _ (by omega)]
    exact wb _ (by omega)

theorem compute {α : Type} {Γ : Context α} {x y : α → Bits} {n b : α → ℕ}
    (step : Transform p.src p.dst) (h : ∀ i, Path p (x i) (y i) (n i) (b i))
    (hx : Word Γ x) (hn : Num Γ n) (hb : Num Γ b) : Word Γ y := by
  choose v hs ht he hv using h
  let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
  have adj (z : Σ i, Fin (n i)) := he z.1 z.2 z.2.isLt
  choose action src dst using adj
  have old : Word Δ (fun z => v z.1 z.2.val) := Word.input Δ none
  have loop : Word Δ (fun z => v z.1 (z.2.val+1)) :=
    (step action (old.congr src)).congr (fun z => (dst z).symm)
  exact (Word.iterateFin (v := v) (hx.congr (fun i => (hs i).symm))
    hn loop hb hv).congr ht

end Path

end GI.RAM.First.Quartic.LabelScheme.Tree
