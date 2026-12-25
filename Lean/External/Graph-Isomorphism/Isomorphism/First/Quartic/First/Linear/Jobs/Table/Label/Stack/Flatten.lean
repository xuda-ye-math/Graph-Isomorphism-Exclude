module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Stack.Chain

@[expose] public section

/-!
# Flattening in execution order

The induction keeps a continuation chain. In a nested call, first
prepare the continuation after the child's return, then prepend the
child, then prepend the call itself. The stack bound counts the
current suspended words plus the number of instructions left.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Stack

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels

variable {Q : Type} {E : Step Q} {x z w : Bits} {u n B : ℕ} {q : List Q}

private theorem size {x : Bits} {t : List Bits} {u n B : ℕ}
    (hx : x.length ≤ u) (le : (saved t).length + (1 + n) * (2*u+2) ≤ B) :
    (startAt x t).length ≤ B := by
  rw [startAt,List.length_cons,pair_length]
  rw [Nat.add_mul,Nat.one_mul] at le
  omega

private theorem stored {k : Bits} (h : (save k).length ≤ u) : 2*k.length+1 ≤ u := by
  have e := congrArg List.length (restored k [])
  rw [List.append_nil,GI.RAM.First.Affine.Control.lower,GI.RAM.First.Affine.Control.tag,
    List.length_cons,List.length_cons,List.length_cons,pair_length] at e
  omega

theorem prepend (h : Trace E u x z q n) (t : List Bits) (s : List (Tick E))
    (cs : Chain w B s) (hs : tape w s 0 = resume z t)
    (le : (saved t).length + n * (2*u+2) ≤ B) :
    ∃ l : List (Tick E), Chain w B l ∧ tape w l 0 = startAt x t ∧
      l.flatMap Tick.log = q ++ s.flatMap Tick.log ∧ l.length ≤ n + s.length := by
  induction h generalizing t s with
  | @done x z l hx step =>
    refine ⟨.live x (.done z) l t step :: s,
      .step (size (n := 0) hx le) hs.symm cs,rfl,rfl,?_⟩
    rw [List.length_cons,Nat.add_comm]
  | @tail x y z l r n hx step _ child =>
    have room := le
    rw [Nat.add_mul,Nat.one_mul] at room
    obtain ⟨a,ca,ha,eq,la⟩ := child t s cs hs (by omega)
    refine ⟨.live x (.tail y) l t step :: a,.step (size hx le) ha.symm ca,rfl,?_,?_⟩
    · rw [List.flatMap_cons,eq,List.append_assoc]
      rfl
    rw [List.length_cons]
    omega
  | @call x k y v z l q r n m hx hk step _ _ child rest =>
    have room := le
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at room
    obtain ⟨a,ca,ha,eq,la⟩ := rest t s cs hs (by omega)
    obtain ⟨b,cb,hb,er,lb⟩ := child (k :: t) a ca ha (by
      rw [saved,pair_length]
      have := stored hk
      omega)
    refine ⟨.live x (.call k y) l t step :: b,.step
      (size (n := n + m) hx (by rw [← Nat.add_assoc]; exact le)) hb.symm cb,rfl,?_,?_⟩
    · simp only [List.flatMap_cons,Tick.log,er,eq,List.append_assoc]
    rw [List.length_cons]
    omega
  | @raise _ _ _ n m _ hn ih =>
    have hm := Nat.mul_le_mul_right (2*u+2) hn
    obtain ⟨l,cl,hl,eq,ll⟩ := ih t s cs hs (by omega)
    exact ⟨l,cl,hl,eq,by omega⟩

end GI.Quartic.TableRAM.Primitive.Labelled.Stack

