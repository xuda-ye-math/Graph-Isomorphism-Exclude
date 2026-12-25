module

public import GIMachine.Quartic.Solvable.Multiplicative.Period
public import GIMachine.First.Atom.Probe.Lists

@[expose] public section

/-!
# The scalar images of a supplied generator list

Each generator and its scalar image are accessed under the same
list index. The order of a primary component is bounded even when the
input list is empty or the character is trivial.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula Image Atom GI.FiniteAlgebra GI.FiniteAlgebra.Transport

section

variable {G K : Type} [Group G] [CommGroup K]

def pairs (s : List G) (f : G →* K) := s.map fun g => (g,f g)

theorem paired (s : List G) (f : G →* K) (z : G × K) (hz : z ∈ pairs s f) :
    f z.1 = z.2 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
  rfl

variable [DecidableEq K]

def sizes (n : ℕ) (s : List G) (f : G →* K) :=
  (smallPrimes n).map (primarySize n.factorial (pairs s f))

theorem sizes_prod (n : ℕ) (s : List G) (f : G →* K) :
    (sizes n s f).prod = imageOrder n (pairs s f) := rfl

variable [Finite K]

theorem primary_bound (v : View) (s : List v.G) (f : v.G →* K)
    {r : ℕ} (hr : r.Prime) :
    primarySize v.n.factorial (pairs s f) r ≤ v.n + 1 := by
  let z := bestPair v.n.factorial (pairs s f) r
  have h : f z.1 = z.2 := bestPair_maps (pairs s f) f (paired s f) _ _
  change r ^ height r v.n.factorial z.2 ≤ _
  rw [← h,score_eq v f _ hr]
  exact image_order_le v f _ hr

theorem sizes_pos (v : View) (s : List v.G) (f : v.G →* K) :
    (sizes v.n s f).prod ≠ 0 :=
  (Nat.pos_of_dvd_of_pos (imageOrder_dvd v.n (pairs s f) f (paired s f) (killed v f))
    (Nat.factorial_pos _)).ne'

end

variable {α : Type}

structure Inputs (Γ : Context α) (v : α → View) (s : ∀ a, List (v a).G)
    {H : α → Type} [∀ a, CommGroup (H a)] (f : ∀ a, (v a).G →* H a)
    (encode : ∀ a, H a → Bits) : Prop where
  scalar : Data Γ H encode
  degree : Num Γ (fun a => (v a).n)
  generators : PermList Γ (fun a => (s a).map (v a).act)
  images : Word (Γ.bindFin (fun a => (s a).length))
    (fun z => encode z.1 (f z.1 ((s z.1).get z.2)))

namespace Inputs

variable {Γ : Context α} {v : α → View} {s : ∀ a, List (v a).G}
    {H : α → Type} [∀ a, CommGroup (H a)] {f : ∀ a, (v a).G →* H a}
    {encode : ∀ a, H a → Bits} (I : Inputs Γ v s f encode)

include I

theorem weaken {β : Type} {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Inputs Δ (fun b => v (e b)) (fun b => s (e b)) (fun b => f (e b))
      (fun b => encode (e b)) :=
  ⟨I.scalar.weaken inc,I.degree.weaken inc,Word.weaken I.generators inc,
    I.images.weaken (extend inc (fun a => (s a).length))⟩

theorem liftFin (n : α → ℕ) : Inputs (Γ.bindFin n) (fun z => v z.1) (fun z => s z.1)
    (fun z => f z.1) (fun z => encode z.1) :=
  I.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem reindex {β : Type} (e : β → α) : Inputs (Γ.reindex e) (fun b => v (e b))
    (fun b => s (e b)) (fun b => f (e b)) (fun b => encode (e b)) :=
  I.weaken (e := e) ⟨id,fun _ _ => rfl⟩

theorem count : Num Γ (fun a => (s a).length) := Probe.length v s I.generators

theorem source_words : Word (Γ.bindFin (fun a => (s a).length))
    (fun z => source (v z.1) ((s z.1).get z.2)) := Probe.read v s I.degree I.generators

variable [∀ a, Finite (H a)] [∀ a, DecidableEq (H a)]

theorem scores {r : α → ℕ} (hr : Num Γ r) (prime : ∀ a, (r a).Prime) :
    Num (Γ.bindFin (fun a => (s a).length)) (fun z =>
      r z.1 ^ height (r z.1) (v z.1).n.factorial (f z.1 ((s z.1).get z.2))) := by
  let n := fun a => (s a).length
  let g := fun z : Σ a, Fin (n a) => (s z.1).get z.2
  let D := I.scalar.liftFin n
  have h := D.factorial_part (fun z => f z.1 (g z)) I.images (I.degree.liftFin n)
    (hr.liftFin n) (fun z => prime z.1)
  apply (D.order (fun z => f z.1 (g z) ^ complementAt (r z.1) (v z.1).n.factorial) h
    ((I.degree.add (Num.const Γ 1)).liftFin n)
    (fun z => image_order_le (v z.1) (f z.1) (g z) (prime z.1))).congr
  exact fun z => (score_eq (v z.1) (f z.1) (g z) (prime z.1)).symm

end Inputs
end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
