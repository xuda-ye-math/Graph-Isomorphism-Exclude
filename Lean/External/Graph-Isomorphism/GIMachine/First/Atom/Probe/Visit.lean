module

public import GIMachine.First.Atom.Probe.Trials
public import GIMachine.First.Atom.Pointwise.Fast

@[expose] public section

/-!
# Updating the centralizer coset

For a nonempty list of trials the first representative becomes the
new coset representative. The new generators consist of an orbit
stabilizer together with differences from this representative, followed
by the service's compression. An empty list causes permanent failure.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe

open Formula Image

section Definition

variable (v : View) (t : List v.G)

def visitStep (z : Answer v) (x : v.X) : Answer v :=
  if z.isSome then
    let a := z.getD ([],1)
    let l := v.D.trials t x a.1 a.2
    l.head?.map fun w => (v.D.join t x a.1 w l,w)
  else none

theorem visit_size (z : Answer v) (x : v.X) :
    (pack (v := v) (visitStep v t z x)).length ≤ v.n ^ 2 + 1 := by
  rw [visitStep]
  split
  · dsimp only
    cases (v.D.trials t x (z.getD ([],1)).1 (z.getD ([],1)).2).head? with
    | none => exact Nat.zero_le _
    | some g =>
      rw [Option.map_some,pack,List.length_cons,← v.size]
      exact Nat.add_le_add_right (v.D.reduce_bound _) 1
  · exact Nat.zero_le _

theorem visit_eq (l : List v.X) (z : Answer v) :
    l.foldl (visitStep v t) z = z.bind fun p => v.D.visit t l p.1 p.2 := by
  induction l generalizing z with
  | nil => cases z <;> rfl
  | cons x l ih =>
    rw [List.foldl_cons,ih]
    cases z with
    | none => rfl
    | some z =>
      obtain ⟨s,g⟩ := z
      change ((v.D.trials t x s g).head?.map (fun w =>
        (v.D.join t x s w (v.D.trials t x s g),w))).bind _ = v.D.visit t (x::l) s g
      rw [Service.Domain.visit]
      cases v.D.trials t x s g <;> rfl

end Definition

variable {α : Type} {Γ : Context α} (v : α → View) (t : ∀ a, List (v a).G)
    (x : ∀ a, (v a).X) (s : ∀ a, List (v a).G) (u : ∀ a, (v a).G)

theorem join (l : ∀ a, List (v a).G) (hn : Num Γ (fun a => (v a).n))
    (ht : PermList Γ (fun a => (t a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hu : Scan.Table Γ (fun a => (v a).act (u a)))
    (hl : PermList Γ (fun a => (l a).map (v a).act)) :
    PermList Γ (fun a => ((v a).D.join (t a) (x a) (s a) (u a) (l a)).map (v a).act) := by
  let r := fun a => Sift.orbitReps (v a).D.ρ (x a) (t a)
  let xs := fun a => (r a).map ((v a).D.ρ.act (x a))
  have hp := images v r x hn (orbit v t x hn ht hx) hx
  have h := Pointwise.fastPointwise v s xs (fun a => (v a).D.points)
    hn hs hp (Pointwise.all_points v hn)
  have hi : Scan.Table Γ (fun a => (v a).act (u a)⁻¹) := hu.inv hn
  have hi' : Scan.Table Γ (fun a => (v a).act ((u a)⁻¹)) := by
    apply Word.congr hi
    intro a
    simp only [map_inv]
  have shift := translate v l (fun a => (u a)⁻¹) hn hl hi'
  refine short v (fun a => (v a).D.pointwise (xs a) (s a) ++ (l a).map (· * (u a)⁻¹)) hn ?_
  apply Word.congr (h.append shift)
  intro a
  simp only [List.map_append,Service.Domain.pointwise]

theorem visit_step (z : ∀ a, Answer (v a))
    (hn : Num Γ (fun a => (v a).n)) (ht : PermList Γ (fun a => (t a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val)) (hz : Saved Γ v z) :
    Saved Γ v (fun a => visitStep (v a) (t a) (z a) (x a)) := by
  let b := fun a => ((z a).getD ([],1)).1
  let g := fun a => ((z a).getD ([],1)).2
  let l := fun a => (v a).D.trials (t a) (x a) (b a) (g a)
  let o := fun a => (l a).head?
  let w := fun a => (o a).getD 1
  let next := fun a => (v a).D.join (t a) (x a) (b a) (w a) (l a)
  have hb := tail v z hn hz
  have hl := trials v t x b g hn ht hx hb (current v z hn hz)
  have ho : PermList Γ (fun a => (o a).toList.map (v a).act) := by
    apply Word.congr (first hl hn)
    intro a
    change ((Codec.permutation (v a).n).list.put
      (((l a).map (v a).act).head?.toList)) = _
    dsimp only [o]
    cases l a <;> rfl
  have hj := join v t x b w l hn ht hx hb (defaultOne v o hn ho) hl
  have done := attach v next o hj ho
  have keep := guardSaved v z (fun a => (o a).map (fun u => (next a,u))) hz done
  apply Word.congr keep
  intro a
  simp only [visitStep,next,w,o,l,b,g]
  cases (v a).D.trials (t a) (x a) ((z a).getD ([],1)).1 ((z a).getD ([],1)).2 <;> rfl

end GI.RAM.First.Atom.Probe
