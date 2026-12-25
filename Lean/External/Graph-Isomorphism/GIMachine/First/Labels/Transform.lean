module

public import GIMachine.First.Restrict.Single
public import GIMachine.First.Restrict.Suffix
public import GIMachine.First.Image.Membership

@[expose] public section

/-!
# Uniform bit transformations for families of labels

A semantic instance can carry a group as a field. To obtain a single
program for the whole family, apply the formula proof to the range of
its input and output words. The range lives in the same universe as
the words even if the given family lives in a larger universe.
-/

namespace GI.RAM.First.Labels

open Formula

universe u v

def Transform {ι : Type u} (x y : ι → Bits) : Prop :=
  ∀ {α : Type} {Γ : Context α} (e : α → ι),
    Word Γ (fun i => x (e i)) → Word Γ (fun i => y (e i))

namespace Transform

variable {ι : Type u} {κ : Type v} {x y z : ι → Bits}

theorem refl (x : ι → Bits) : Transform x x := fun _ hx => hx

theorem trans (f : Transform x y) (g : Transform y z) : Transform x z :=
  fun e h => g e (f e h)

theorem pull (f : Transform x y) (p : κ → ι) :
    Transform (fun j => x (p j)) (fun j => y (p j)) :=
  fun e h => f (p ∘ e) h

theorem program (h : Transform x y) :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (i : ι) (s : State), high k s →
      RunsTo (P k) (s.set 0 (x i)) (s.set 0 (y i)) (A*((x i).length+1)^b) := by
  let f := fun i => (x i, y i)
  let pick : Set.range f → ι := fun a => a.property.choose
  have eq (a : Set.range f) : f (pick a) = a.val := a.property.choose_spec
  let input : Set.range f → Bits := fun a => x (pick a)
  obtain ⟨P,A,b,run⟩ := Restrict.single_program (h pick (Restrict.input input))
  refine ⟨P,A,b,fun k i s hs => ?_⟩
  let j : Set.range f := ⟨f i,i,rfl⟩
  have he : (x (pick j),y (pick j)) = (x i,y i) := eq j
  have e := run k j s hs
  unfold input at e
  rw [(Prod.mk.inj he).1,(Prod.mk.inj he).2] at e
  exact e

theorem length (h : Transform x y) :
    ∃ b : ℕ → ℕ, Poly b ∧ ∀ i n, (x i).length ≤ n → (y i).length ≤ b n := by
  obtain ⟨P,A,b,run⟩ := h.program
  refine ⟨_,Poly.input.add (show Poly (fun n => A * (n+1)^b) from ⟨A,b,fun _ => le_rfl⟩),?_⟩
  intro i n hn
  have e := Driver.register_length (run 0 i ⟨fun _ => [],fun _ => false⟩ (fun _ _ => rfl)) 0
  rw [State.set_here, State.set_here] at e
  exact e.trans (Nat.add_le_add hn (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right hn _) _)))

end Transform

def frame (x : Bits) := Codec.nat.put x.length ++ x

def pair (x y : Bits) := frame x ++ y

theorem frame_length (x : Bits) : (frame x).length = 2*x.length + 1 := by
  rw [frame,List.length_append,Codec.nat_length]
  omega

theorem pair_length (x y : Bits) : (pair x y).length = 2*x.length + 1 + y.length := by
  rw [pair,List.length_append,frame_length]

section

variable {α : Type} {Γ : Context α} {x y : α → Bits} {n : α → ℕ}

theorem readNat (h : Word Γ (fun a => Codec.nat.put (n a) ++ x a)) :
    Num Γ n ∧ Word Γ x :=
  ⟨h.headField.congr (fun _ => field_zero ..),
    (h.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one ..)⟩

theorem splitAt (h : Word Γ (fun a => x a ++ y a)) (hx : Num Γ (fun a => (x a).length)) :
    Word Γ x ∧ Word Γ y := by
  have r : Word Γ y := (h.drop hx).congr (fun _ => List.drop_left ..)
  exact ⟨(Restrict.before_word h r).congr (fun _ => Restrict.before_append ..),r⟩

theorem writePair (hx : Word Γ x) (hy : Word Γ y) :
    Word Γ (fun a => pair (x a) (y a)) :=
  (hx.length.put.append hx).append hy

theorem readPair (h : Word Γ (fun a => pair (x a) (y a))) : Word Γ x ∧ Word Γ y := by
  have h' : Word Γ (fun a => Codec.nat.put (x a).length ++ (x a ++ y a)) :=
    h.congr (fun a => List.append_assoc ..)
  exact splitAt (readNat h').2 (readNat h').1

end

end GI.RAM.First.Labels
