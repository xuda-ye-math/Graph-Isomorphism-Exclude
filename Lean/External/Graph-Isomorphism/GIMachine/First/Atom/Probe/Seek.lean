module

public import GIMachine.First.Atom.Probe.Requests

@[expose] public section

/-!
# Imposing a sequence of point images

A successful step replaces the generators by the compressed point
stabilizer and multiplies the first matching transversal element
on the left of the current representative. Failure persists.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe

open Formula Image

section Definition

variable (v : View) (s : List v.G) (u : v.G) (x y : v.X)

def choose := (Sift.orbitReps v.D.ρ x s).find? (fun r => decide (v.D.ρ.act x (r*u) = y))

def seekStep (z : Answer v) (p : v.X × v.X) : Answer v :=
  if z.isSome then
    let a := z.getD ([],1)
    (choose v a.1 a.2 p.1 p.2).map fun r => (v.D.fix p.1 a.1, r * a.2)
  else none

theorem seek_size (z : Answer v) (p : v.X × v.X) :
    (pack (v := v) (seekStep v z p)).length ≤ v.n ^ 2 + 1 := by
  rw [seekStep]
  split
  · dsimp only
    cases choose v (z.getD ([],1)).1 (z.getD ([],1)).2 p.1 p.2 with
    | none => exact Nat.zero_le _
    | some g =>
      rw [Option.map_some,pack,List.length_cons,← v.size]
      exact Nat.add_le_add_right (v.D.reduce_bound _) 1
  · exact Nat.zero_le _

theorem seek_eq (l : List (v.X × v.X)) (z : Answer v) :
    (l.foldl (seekStep v) z).map Prod.snd =
      z.bind (fun p => v.D.seek l p.1 p.2) := by
  induction l generalizing z with
  | nil => cases z <;> rfl
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    rw [List.foldl_cons,ih]
    cases z with
    | none => rfl
    | some z =>
      obtain ⟨t,g⟩ := z
      change ((choose v t g a b).map (fun r => (v.D.fix a t,r*g))).bind _ =
        v.D.seek ((a,b)::l) t g
      rw [Service.Domain.seek,choose]
      cases (Sift.orbitReps v.D.ρ a t).find? (fun r =>
        decide (v.D.ρ.act a (r*g) = b)) <;> rfl

end Definition

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)
    (u : ∀ a, (v a).G) (x y : ∀ a, (v a).X)

theorem translate (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hu : Scan.Table Γ (fun a => (v a).act (u a))) :
    PermList Γ (fun a => ((s a).map (· * u a)).map (v a).act) := by
  let m := fun a => (s a).length
  have prod := product (fun z : Σ a, Fin (m a) => v z.1) (fun z => (s z.1).get z.2)
    (fun z => u z.1) (hn.liftFin m) (read v s hn hs) (hu.liftFin m)
  apply Word.congr (mapTables (l := s) (fun a g => (v a).act (g * u a))
    (length v s hs) prod)
  intro a
  simp only [List.map_map, Function.comp_def]

theorem choice (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hu : Scan.Table Γ (fun a => (v a).act (u a)))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hy : Num Γ (fun a => ((v a).e (y a)).val)) :
    PermList Γ (fun a => (choose (v a) (s a) (u a) (x a) (y a)).toList.map (v a).act) := by
  let r := fun a => Sift.orbitReps (v a).D.ρ (x a) (s a)
  let m := fun a => (r a).length
  let p := fun a g => decide ((v a).D.ρ.act (x a) (g*u a) = y a)
  let t := fun z : Σ a, Fin (m a) => v z.1
  have hr := orbit v s x hn hs hx
  have prod := product t (fun z => (r z.1).get z.2) (fun z => u z.1)
    (hn.liftFin m) (read v r hn hr) (hu.liftFin m)
  have img := move t (fun z => x z.1) (fun z => (r z.1).get z.2 * u z.1)
    (hn.liftFin m) (hx.liftFin m) prod
  refine find v r p hn hr ?_
  apply (img.iteEq (hy.liftFin m) (Num.const _ 1) (Num.const _ 0)).congr
  intro z
  simp only [p,t,Fin.val_inj,Equiv.apply_eq_iff_eq,decide_eq_true_eq]
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem seek_step (z : ∀ a, Answer (v a))
    (hn : Num Γ (fun a => (v a).n)) (hz : Saved Γ v z)
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hy : Num Γ (fun a => ((v a).e (y a)).val)) :
    Saved Γ v (fun a => seekStep (v a) (z a) (x a,y a)) := by
  let l := fun a => ((z a).getD ([],1)).1
  let g := fun a => ((z a).getD ([],1)).2
  let c := fun a => choose (v a) (l a) (g a) (x a) (y a)
  have hl := tail v z hn hz
  have hg := current v z hn hz
  have h := choice v l g x y hn hl hg hx hy
  have shifted := translate v (fun a => (c a).toList) g hn h hg
  have h' : PermList Γ (fun a => ((c a).map (· * g a)).toList.map (v a).act) := by
    apply Word.congr shifted
    intro a
    dsimp only
    cases c a <;> rfl
  let stab := fun a => (v a).D.fix (x a) (l a)
  have done := attach v stab (fun a => (c a).map (· * g a)) (fix v l x hn hl hx) h'
  have keep := guardSaved v z (fun a => ((c a).map (· * g a)).map
    (fun r => (stab a,r))) hz done
  apply Word.congr keep
  intro a
  simp only [seekStep,Option.map_map,Function.comp_def,stab,c,l,g]

theorem coordinate {l : ∀ a, List ((v a).X × (v a).X)}
    (f : ∀ a, ((v a).X × (v a).X) → (v a).X)
    (h : Points Γ v (fun a => (l a).map (f a)))
    (i : ∀ a, Fin (l a).length) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => ((v a).e (f a ((l a).get (i a)))).val) := by
  apply (Pointwise.get_num v (fun a => (l a).map (f a))
    (fun a => (i a).cast (List.length_map (f a)).symm) h hi).congr
  intro a
  simp

theorem seek (l : ∀ a, List ((v a).X × (v a).X))
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hu : Scan.Table Γ (fun a => (v a).act (u a)))
    (hx : Points Γ v (fun a => (l a).map Prod.fst))
    (hy : Points Γ v (fun a => (l a).map Prod.snd)) :
    PermList Γ (fun a => ((v a).D.seek (l a) (s a) (u a)).toList.map (v a).act) := by
  let f := fun a => seekStep (v a)
  let init := fun a => some (s a,u a)
  have nl : Num Γ (fun a => (l a).length) :=
    (Pointwise.count_num v (fun a => (l a).map Prod.fst) hx).congr (fun _ => List.length_map _)
  have run : Saved Γ v (fun a => (l a).foldl (f a) (init a)) := by
    refine fold v init l f hn (save v s u hs hu) nl (fun a => seek_size (v a)) ?_
    intro β Δ e port hp i hi z hz
    let d := fun b => v (e b)
    let xs := fun b => l (e b)
    have left := coordinate d (l := xs) (fun _ => Prod.fst) (Word.pull hx e port hp) i hi
    have right := coordinate d (l := xs) (fun _ => Prod.snd) (Word.pull hy e port hp) i hi
    exact seek_step d (fun b => ((xs b).get (i b)).1) (fun b => ((xs b).get (i b)).2)
      z (hn.pull e port hp) hz left right
  apply Word.congr (output v (fun a => (l a).foldl (f a) (init a)) hn run)
  intro a
  have he := seek_eq (v a) (l a) (init a)
  change Option.map Prod.snd ((l a).foldl (f a) (init a)) = (v a).D.seek (l a) (s a) (u a) at he
  dsimp only
  rw [← he]
  cases (l a).foldl (f a) (init a) <;> rfl

end GI.RAM.First.Atom.Probe
