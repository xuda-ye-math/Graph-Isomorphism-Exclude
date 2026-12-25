module

public import GIMachine.Auxiliary.SingleExponential.Components.Lift.Chain
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-!
# Wires for lifts over a faithful permutation domain

Each retained row consists of a projected permutation and an auxiliary
word. The algorithms use the projection to compare labels. Products
and inverses act on the actual auxiliary words.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components.Lift

open Formula First First.Atom First.Image First.Labels Quartic Quartic.Aligned.Common

namespace Model

variable (M : Model)

abbrev label := M.v.act.comp M.down

def tags (s : List M.E) := Aligned.Common.fields (s.map M.tag)
def pack (s : List M.E) := pair ((Codec.permutation M.v.n).list.put (s.map M.label)) (M.tags s)

def room (m : ℕ) := 2 * Probe.space M.v.n m + 1 + m * (2*M.cap+1)

theorem tags_bound (s : List M.E) :
    (M.tags s).length ≤ s.length * (2*M.cap+1) := by
  induction s with
  | nil => simp [tags,Aligned.Common.fields]
  | cons e s ih =>
    change (Driver.frame (M.tag e) ++ M.tags s).length ≤ (s.length+1) * _
    rw [List.length_append,Driver.frame_length,Nat.succ_mul s.length,Nat.add_comm (s.length * _)]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (M.bound e)) _) ih

theorem pack_bound (s : List M.E) (m : ℕ) (h : s.length ≤ m) :
    (M.pack s).length ≤ M.room m := by
  rw [pack,pair_length,room]
  have hp := Probe.list_size (b := m) (s.map M.label) (by rw [List.length_map]; exact h)
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hp) _)
    ((M.tags_bound s).trans (Nat.mul_le_mul_right _ h))

end Model

variable {α β : Type} {Γ : Context α} {Δ : Context β} {M : α → Model}

structure Operations (Γ : Context α) (M : α → Model) : Prop where
  degree : Num Γ (fun a => (M a).v.n)
  capacity : Num Γ (fun a => (M a).cap)
  one : Word Γ (fun a => (M a).tag 1)
  multiply : ∀ {β : Type} {Δ : Context β} {f : β → α}, Inclusion Γ Δ f →
    ∀ x y : ∀ b, (M (f b)).E,
      Word Δ (fun b => (M (f b)).tag (x b)) → Word Δ (fun b => (M (f b)).tag (y b)) →
      Word Δ (fun b => (M (f b)).tag (x b * y b))
  invert : ∀ {β : Type} {Δ : Context β} {f : β → α}, Inclusion Γ Δ f →
    ∀ x : ∀ b, (M (f b)).E, Word Δ (fun b => (M (f b)).tag (x b)) →
      Word Δ (fun b => (M (f b)).tag (x b)⁻¹)

namespace Operations

variable (o : Operations Γ M)

include o

theorem weaken {f : β → α} (i : Inclusion Γ Δ f) : Operations Δ (M ∘ f) where
  degree := o.degree.weaken i
  capacity := o.capacity.weaken i
  one := o.one.weaken i
  multiply j := o.multiply (f := f ∘ _) ⟨j.port ∘ i.port,fun k b =>
    (j.value (i.port k) b).trans (i.value k _)⟩
  invert j := o.invert (f := f ∘ _) ⟨j.port ∘ i.port,fun k b =>
    (j.value (i.port k) b).trans (i.value k _)⟩

theorem liftFin (n : α → ℕ) : Operations (Γ.bindFin n) (M ∘ Sigma.fst) :=
  o.weaken ⟨some,fun _ _ => rfl⟩

theorem mul (x y : ∀ a, (M a).E)
    (hx : Word Γ (fun a => (M a).tag (x a))) (hy : Word Γ (fun a => (M a).tag (y a))) :
    Word Γ (fun a => (M a).tag (x a * y a)) :=
  o.multiply (f := id) ⟨id,fun _ _ => rfl⟩ x y hx hy

theorem inv (x : ∀ a, (M a).E) (hx : Word Γ (fun a => (M a).tag (x a))) :
    Word Γ (fun a => (M a).tag (x a)⁻¹) :=
  o.invert (f := id) ⟨id,fun _ _ => rfl⟩ x hx

theorem room {m : α → ℕ} (hm : Num Γ m) : Num Γ (fun a => (M a).room (m a)) :=
  let two := Num.const Γ 2
  let one := Num.const Γ 1
  ((two.mul (Probe.space_num o.degree hm)).add one).add (hm.mul ((two.mul o.capacity).add one))

end Operations
end GI.RAM.Auxiliary.SingleExponential.Components.Lift
