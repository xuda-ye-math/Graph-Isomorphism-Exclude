module

public import GIMachine.First.Atom.Probe.Fix
public import GIMachine.First.Image.Locate
public import GIMachine.First.Labels.Transform
public import GIMachine.Quartic.Aligned.Common.Fields

@[expose] public section

/-!
# Transporting bounded data along a faithful permutation computation

The visible permutation of an element uniquely determines its attached
word. The only operations required on these words are the identity,
product and inverse. Their formulas may read the original inputs in every
loop context. The capacity bounds an individual word, not the group order.
-/

noncomputable section

namespace GI.RAM.Quartic.Evaluate

open Formula First First.Atom First.Image First.Labels Aligned.Common

structure Model where
  v : View
  tag : v.G → Bits
  cap : ℕ
  bound : ∀ g, (tag g).length ≤ cap

namespace Model

variable (M : Model)

def tags (s : List M.v.G) := Aligned.Common.fields (s.map M.tag)

def pack (s : List M.v.G) :=
  pair ((Codec.permutation M.v.n).list.put (s.map M.v.act)) (M.tags s)

def room (m : ℕ) := 2 * Probe.space M.v.n m + 1 + m * (2*M.cap+1)

theorem tags_bound (s : List M.v.G) :
    (M.tags s).length ≤ s.length * (2*M.cap+1) := by
  induction s with
  | nil => simp [tags, Aligned.Common.fields]
  | cons g s ih =>
    change (Driver.frame (M.tag g) ++ M.tags s).length ≤ (s.length+1) * _
    rw [List.length_append, Driver.frame_length, Nat.succ_mul s.length, Nat.add_comm (s.length * _)]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (M.bound g)) _) ih

theorem pack_bound (s : List M.v.G) (m : ℕ) (h : s.length ≤ m) :
    (M.pack s).length ≤ M.room m := by
  rw [pack, pair_length, room]
  have hp := Probe.list_size (b := m) (s.map M.v.act) (by rw [List.length_map]; exact h)
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hp) _)
    ((M.tags_bound s).trans (Nat.mul_le_mul_right _ h))

end Model

variable {α β : Type} {Γ : Context α} {Δ : Context β}

structure Operations (Γ : Context α) (M : α → Model) : Prop where
  degree : Num Γ (fun a => (M a).v.n)
  capacity : Num Γ (fun a => (M a).cap)
  one : Word Γ (fun a => (M a).tag 1)
  multiply : ∀ {β : Type} (Δ : Context β) (e : β → α) (r : Γ.Key → Δ.Key),
    (∀ i b, Δ.val (r i) b = Γ.val i (e b)) → ∀ g h : ∀ b, (M (e b)).v.G,
    Word Δ (fun b => (M (e b)).tag (g b)) → Word Δ (fun b => (M (e b)).tag (h b)) →
    Word Δ (fun b => (M (e b)).tag (g b * h b))
  invert : ∀ {β : Type} (Δ : Context β) (e : β → α) (r : Γ.Key → Δ.Key),
    (∀ i b, Δ.val (r i) b = Γ.val i (e b)) → ∀ g : ∀ b, (M (e b)).v.G,
    Word Δ (fun b => (M (e b)).tag (g b)) → Word Δ (fun b => (M (e b)).tag (g b)⁻¹)

namespace Operations

variable {M : α → Model} (o : Operations Γ M)
include o

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (hr : ∀ i b, Δ.val (r i) b = Γ.val i (e b)) :
    Operations Δ (fun b => M (e b)) where
  degree := o.degree.pull e r hr
  capacity := o.capacity.pull e r hr
  one := o.one.pull e r hr
  multiply Θ f s hs := o.multiply Θ (e ∘ f) (s ∘ r) fun i b =>
    (hs (r i) b).trans (hr i (f b))
  invert Θ f s hs := o.invert Θ (e ∘ f) (s ∘ r) fun i b =>
    (hs (r i) b).trans (hr i (f b))

theorem liftFin (n : α → ℕ) : Operations (Γ.bindFin n) (fun z => M z.1) :=
  o.pull Sigma.fst some (fun _ _ => rfl)

theorem mul (g h : ∀ a, (M a).v.G)
    (hg : Word Γ (fun a => (M a).tag (g a))) (hh : Word Γ (fun a => (M a).tag (h a))) :
    Word Γ (fun a => (M a).tag (g a * h a)) :=
  o.multiply Γ id id (fun _ _ => rfl) g h hg hh

theorem inv (g : ∀ a, (M a).v.G) (hg : Word Γ (fun a => (M a).tag (g a))) :
    Word Γ (fun a => (M a).tag (g a)⁻¹) :=
  o.invert Γ id id (fun _ _ => rfl) g hg

theorem room {m : α → ℕ} (hm : Num Γ m) : Num Γ (fun a => (M a).room (m a)) :=
  let two := Num.const Γ 2
  let one := Num.const Γ 1
  ((two.mul (Probe.space_num o.degree hm)).add one).add (hm.mul ((two.mul o.capacity).add one))

end Operations

end GI.RAM.Quartic.Evaluate
