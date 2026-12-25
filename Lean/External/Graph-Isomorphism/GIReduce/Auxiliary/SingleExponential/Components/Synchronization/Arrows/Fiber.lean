module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Data
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Data

@[expose] public section

/-!
# Numbering children in their original order

The filter on the parent projection fixes the order once and for all.
A group element fixing the parent moves every selected child to a
unique selected child. This characterization also determines each entry
of the associated permutation table.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Position.Batches Ideals Aggregate Arrows

namespace Arrows.Ordered

section List

variable {n k : ℕ}

private theorem rowCount (l : List (Fin n)) (u : Set (Fin n)) (h : l.Nodup)
    (e : ∀ i, i ∈ l ↔ i ∈ u) : l.length = u.ncard := by
  have hu : u = ↑l.toFinset := by
    ext i
    rw [Finset.mem_coe, List.mem_toFinset, e]
  rw [hu, Set.ncard_coe_finset, List.toFinset_card_of_nodup h]

private theorem rowCover (l : List (Fin n)) (h : l.length = k) (z : Fin n) :
    z ∈ l ↔ ∃ j : Fin k, l.get (Fin.cast h.symm j) = z := by
  subst h
  rw [List.mem_iff_get]
  exact Iff.rfl

private theorem rowUnique (l : List (Fin n)) (h : l.length = k) (d : l.Nodup) :
    Function.Injective (fun j : Fin k => l.get (Fin.cast h.symm j)) := by
  subst h
  intro a b hab
  exact d.get_inj_iff.mp hab

private theorem rowEncode (l : List (Fin n)) (h : l.length = k) :
    List.ofFn (fun j : Fin k => (l.get (Fin.cast h.symm j)).val) = l.map Fin.val := by
  subst h
  show List.ofFn (Fin.val ∘ l.get) = _
  rw [← List.map_ofFn, List.ofFn_get]

end List

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W] [Finite W]
    {P R : Family F G W} {x y : W} {d : Hand} {A : Demand P R x y d}
    {D : Deck G} {c : D.Index → (vertex P R d).Center} {k : ℕ}
    (L : Level (vertex P R d).motion A.action A.c D.action c)
    (f : A.Index → D.Index) (mem : ∀ i z, z ∈ L.mem i ↔ f z = i)
    (card : ∀ i, (L.mem i).ncard = k) (i : D.Index)

def rows := (List.finRange A.n).filter (fun z => decide (f z = i))

include mem in
theorem mem_rows (z : A.Index) : z ∈ rows (A := A) (D := D) f i ↔ z ∈ L.mem i := by
  rw [rows, List.mem_filter, and_iff_right (List.mem_finRange _), decide_eq_true_eq, mem]

include mem card in
theorem length : (rows (A := A) (D := D) f i).length = k :=
  (rowCount _ _ ((List.nodup_finRange _).filter _) (mem_rows L f mem i)).trans (card i)

def atRow (j : Fin k) : A.Index :=
  (rows (A := A) (D := D) f i).get (Fin.cast (length L f mem card i).symm j)

theorem cover (z : A.Index) : z ∈ L.mem i ↔ ∃ j, atRow L f mem card i j = z :=
  (mem_rows L f mem i z).symm.trans (rowCover _ (length L f mem card i) z)

theorem injective : Function.Injective (atRow L f mem card i) :=
  rowUnique _ (length L f mem card i) ((List.nodup_finRange _).filter _)

theorem encode : List.ofFn (fun j => (atRow L f mem card i j).val) =
    (rows (A := A) (D := D) f i).map Fin.val :=
  rowEncode _ (length L f mem card i)

theorem belongs (j : Fin k) : atRow L f mem card i j ∈ L.mem i :=
  (cover L f mem card i _).mpr ⟨j, rfl⟩

variable (N : Subgroup G) (h : N ≤ D.action.stabilizer i)

include h in
theorem moves (j : Fin k) (g : N) :
    ∃ t, atRow L f mem card i t = A.action.act (atRow L f mem card i j) g.val := by
  apply (cover L f mem card i _).mp
  have he : D.action.act i g.val = i := h g.property
  have hm := L.act_mem i g.val _ (belongs L f mem card i j)
  rwa [he] at hm

def action : RightAction N (Fin k) where
  act j g := (moves L f mem card i N h j g).choose
  act_one j := by
    apply injective L f mem card i
    exact (moves L f mem card i N h j 1).choose_spec.trans (A.action.act_one _)
  act_mul j g t := by
    apply injective L f mem card i
    rw [(moves L f mem card i N h j (g * t)).choose_spec,
      (moves L f mem card i N h _ t).choose_spec, (moves L f mem card i N h j g).choose_spec]
    exact A.action.act_mul _ _ _

def fiber : Fiber A (c i) N k where
  z := atRow L f mem card i
  center j := L.fiber i _ (belongs L f mem card i j)
  action := action L f mem card i N h
  move j g := (moves L f mem card i N h j g).choose_spec

end Arrows.Ordered

namespace Tree

variable {p : ℕ} [Fact p.Prime] {G W : Type} [Group G] [Ring W]
    [Algebra (ZMod p) W] [Finite W] {P R : Family (ZMod p) G W} {x y : W} {d : Hand}

namespace FailedLarge

variable {A : Demand P R x y d} {l : List G} {s C : ℕ}
    (B : FailedLarge A l s C) (i : B.deck.Index)
    (N : Subgroup G) (h : N ≤ B.deck.action.stabilizer i)

theorem k_pos : 0 < B.k := by
  rw [← B.card (deckBase B.deck)]
  exact (B.level.nonempty _).ncard_pos

def fiber : Fiber B.child (deckCenter A B.deck i) N B.k :=
  Ordered.fiber B.level B.proj B.mem B.card i N h

theorem mem_fiber (z : B.child.Index) :
    z ∈ B.level.mem i ↔ ∃ j, (B.fiber i N h).z j = z :=
  Ordered.cover B.level B.proj B.mem B.card i z

theorem fiber_inj : Function.Injective (B.fiber i N h).z :=
  Ordered.injective B.level B.proj B.mem B.card i

end FailedLarge

namespace SmallRoot

variable {A : Demand P R x y d} {s C : ℕ}
    (B : SmallRoot A s C) (i : B.deck.Index)
    (N : Subgroup G) (h : N ≤ B.deck.action.stabilizer i)

theorem k_pos : 0 < B.k := by
  rw [← B.card (deckBase B.deck)]
  exact (B.level.nonempty _).ncard_pos

def fiber : Fiber B.child (deckCenter A B.deck i) N B.k :=
  Ordered.fiber B.level B.proj B.mem B.card i N h

theorem mem_fiber (z : B.child.Index) :
    z ∈ B.level.mem i ↔ ∃ j, (B.fiber i N h).z j = z :=
  Ordered.cover B.level B.proj B.mem B.card i z

theorem fiber_inj : Function.Injective (B.fiber i N h).z :=
  Ordered.injective B.level B.proj B.mem B.card i

end SmallRoot

end Tree
end GI.Auxiliary.SingleExponential.Components.Synchronization
