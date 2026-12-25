module

public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Core.Visible.Stabilizer
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-!
# Repeated point stabilization with a compressed list after every step
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.FiniteAlgebra.Transport GI.Tables GI.Service

section

variable {v : Atom.View} {Y : Type} [DecidableEq Y] (ρ : RightAction v.G Y)
    (k : ℕ) (xs : List Y) (s : List v.G)

theorem snoc (x : Y) :
    fixMany v.D ρ k (xs ++ [x]) s = v.D.reduce
      ((Bounded.stabilize ρ x (fixMany v.D ρ k xs s) k).getD []) := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem remain (h : ∀ x ∈ xs, Small ρ k (listGroup s) x) (i : Fin xs.length) :
    Small ρ k (listGroup (fixMany v.D ρ k (xs.take i.val) s)) (xs.get i) := by
  have bound : ∀ x ∈ xs.take i.val, Small ρ k (listGroup s) x :=
    fun x hx => h x (List.mem_of_mem_take hx)
  intro t ht
  apply h _ (List.get_mem _ i)
  intro y hy
  obtain ⟨g,hg,eq⟩ := ht y hy
  exact ⟨g,((fixMany_correct v.D ρ k _ s bound g).mp hg).1,eq⟩

end

variable {α : Type} {Γ : Context α} (v : α → Atom.View) {Y : α → Type} [∀ i, DecidableEq (Y i)]
    (ρ : ∀ i, RightAction (v i).G (Y i)) (xs : ∀ i, List (Y i)) (s : ∀ i, List (v i).G)

theorem many {k b : α → ℕ} (hn : Num Γ (fun i => (v i).n))
    (hb : Num Γ b) (cap : ∀ i, k i ≤ b i)
    (short : ∀ i, (s i).length ≤ Fintype.card (v i).X ^ 2)
    (hs : PermList Γ (fun i => (s i).map (v i).act))
    (hl : Num Γ (fun i => (xs i).length))
    (small : ∀ i x, x ∈ xs i → Small (ρ i) (k i) (listGroup (s i)) x)
    (cmp : One (Γ.bindFin fun i => (xs i).length) (fun z => v z.1) (Y := fun z => Y z.1)
      (fun z => ρ z.1) (fun z => (xs z.1).get z.2)) :
    PermList Γ (fun i => (fixMany (v i).D (ρ i) (k i) (xs i) (s i)).map (v i).act) := by
  let n := fun i => (xs i).length
  let t := fun i j => fixMany (v i).D (ρ i) (k i) ((xs i).take j) (s i)
  let w := fun i j => (Codec.permutation (v i).n).list.put ((t i j).map (v i).act)
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  have prev : PermList Δ (fun z => (t z.1 z.2.val).map (v z.1).act) := Word.input Δ none
  have step : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    have h := cmp.pull (Δ := Δ) id some (fun _ _ => rfl)
    have size : Num Δ (fun z => b z.1) := hb.pull Sigma.fst (fun j => some (some j))
      (fun _ _ => rfl)
    have run := h.step (fun z => t z.1 z.2.val) prev size (k := fun z => k z.1)
      (fun z => cap z.1) (fun z => remain (v := v z.1) (ρ z.1) (k z.1) (xs z.1) (s z.1)
        (small z.1) z.2)
    apply Word.congr run
    intro z
    simp only [w,t,id_eq,List.take_succ_eq_append_getElem z.2.isLt,snoc,List.get_eq_getElem]
  have budget := Atom.Probe.space_num hn ((hn.mul hn).congr fun _ => (pow_two _).symm)
  have fit : ∀ i j, j ≤ n i → (w i j).length ≤ Atom.Probe.space (v i).n ((v i).n^2) := by
    intro i j _
    apply Atom.Probe.list_size
    rw [List.length_map,← (v i).size]
    exact fixMany_short _ _ _ _ _ (short i)
  apply Word.congr (Word.iterateFin (v := w) hs hl step budget fit)
  intro i
  simp only [w,t,List.take_length]

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
