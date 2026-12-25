module

public import GIMachine.First.Quartic.LabelScheme.Roster
public import GIMachine.First.Affine.Single.Letters.Sign
public import GITheory.Vector.Source.Atoms.Branch

@[expose] public section

/-!
# Computing all membership colors in four subsets
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms

open Formula Image GI.RAM.First.Quartic.LabelScheme GI.Vector.Source.Atoms

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {n : α → ℕ} {B : ∀ i, Fin 4 → Finset (Fin (n i))}

theorem allConstants {X : Type} [Fintype X] {p : α → X → Prop}
    (h : ∀ x, Num Γ (fun i => bit (p i x))) :
    Num Γ (fun i => bit (∀ x, p i x)) := by
  classical
  suffices ∀ s : Finset X, Num Γ (fun i => bit (∀ x ∈ s, p i x)) by
    simpa only [Finset.mem_univ,forall_true_left] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact (Num.const Γ 1).congr fun i => (bit_true (by simp)).symm
  | @insert x s _ ih =>
    apply (bit_and (h x) ih).congr
    intro i
    rw [Finset.forall_mem_insert]

theorem iffBit {p q : α → Prop} (hp : Num Γ (fun i => bit (p i)))
    (hq : Num Γ (fun i => bit (q i))) : Num Γ (fun i => bit (p i ↔ q i)) :=
  (bit_eq_num hp hq).congr fun i => congrArg bit (propext
    ⟨fun h => by rw [← bit_eq (p i),← bit_eq (q i),h],fun h => congrArg bit (propext h)⟩)

theorem impliesBit {p q : α → Prop} (hp : Num Γ (fun i => bit (p i)))
    (hq : Num Γ (fun i => bit (q i))) : Num Γ (fun i => bit (p i → q i)) :=
  (bit_not (bit_and hp (bit_not hq))).congr fun _ =>
    congrArg bit (propext (by rw [not_and,not_not]))

theorem cardinal {p : ∀ i, Fin (n i) → Prop} [∀ i, DecidablePred (p i)]
    (hn : Num Γ n) (h : Num (Γ.bindFin n) (fun z => bit (p z.1 z.2))) :
    Num Γ (fun i => Fintype.card {x // p i x}) := by
  apply (Num.sumFin hn (f := fun i x => bit (p i x)) h).congr
  intro i
  rw [Fintype.card_subtype]
  have eq (x : Fin (n i)) : bit (p i x) = if p i x then 1 else 0 := by simp [bit]
  simp only [eq,Finset.sum_boole,Nat.cast_id]

structure Table (Γ : Context α) {n : α → ℕ} (B : ∀ i, Fin 4 → Finset (Fin (n i))) : Prop where
  size : Num Γ n
  sets : ∀ j, SetWord Γ (fun i => B i j)

namespace Table

variable (h : Table Γ B)
include h

theorem pull (inc : Inclusion Γ Δ e) : Table Δ (fun i => B (e i)) :=
  ⟨h.size.weaken inc,fun j => (h.sets j).pull e inc.port inc.value⟩

theorem liftFin (m : α → ℕ) : Table (Γ.bindFin m) (fun z => B z.1) :=
  ⟨h.size.liftFin m,fun j => (h.sets j).liftFin m⟩

theorem color (x : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val))
    (c : Fin 4 → Bool) : Num Γ (fun i => bit (pattern (B i) (x i) = c)) := by
  apply (allConstants (p := fun i j => pattern (B i) (x i) j = c j) ?_).congr
  · exact fun _ => congrArg bit (propext funext_iff.symm)
  intro j
  have t := (h.sets j).mem x hx
  cases c j
  · exact (bit_not t).congr fun i => by rw [pattern,decide_eq_false_iff_not]
  exact t.congr fun i => by rw [pattern,decide_eq_true_eq]

theorem count (c : Color) : Num Γ (fun i => Fintype.card (Atom (B i) c)) :=
  cardinal (p := fun i x => pattern (B i) x = c.val) h.size
    ((h.liftFin n).color Sigma.snd (Num.finIndex Γ n) c.val)

theorem same (x y : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) :
    Num Γ (fun i => bit (pattern (B i) (x i) = pattern (B i) (y i))) := by
  have p := allConstants (p := fun i j => x i ∈ B i j ↔ y i ∈ B i j)
    (fun j => iffBit ((h.sets j).mem x hx) ((h.sets j).mem y hy))
  exact p.congr fun _ => by simp only [funext_iff,pattern,decide_eq_decide]

end Table

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms
