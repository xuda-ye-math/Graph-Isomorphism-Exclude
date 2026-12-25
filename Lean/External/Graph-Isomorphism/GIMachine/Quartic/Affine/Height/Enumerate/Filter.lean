module

public import GIMachine.Quartic.Affine.Height.Enumerate.Rows
public import GIMachine.Quartic.Affine.Height.Enumerate.Candidate
public import GIMachine.Quartic.Affine.Height.Enumerate.Scan

@[expose] public section

/-!
# The two retention tests at a height node

Pass to a simple projection only when the derived subgroup test and
the seed test both succeed. Carry the upper and lower generator lists
through the dependent branches in their original numbers.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate

open Formula Image GI.Height.Compute GI.Vector.Affine.Search

section One

variable (v : Atom.View) (s : List v.G) (hs : listGroup s = ⊤) (B : NodeAt v) (u : B.Head)

def perfect := u.upper.group ≤ (B.derivedOver v.D u.upper s hs).group

def trial (h : perfect v s hs B u) : Trial v := by
  have hp := (B.section_perfect v.D u.upper s hs).mp h
  have := B.section_nontrivial u.upper u.strict
  have hc := (u.kind.resolve_left (Group.IsPerfect.not_isMulCommutative _)).2
  exact ⟨B,u.upper,hc,hp,⟨u.seed,(u.witness hp).1⟩,(u.witness hp).2⟩

def screen (x : Trial v) : Option (Hit v) :=
  letI := x.simple v.D
  if he : IsSimpleGroup x.S then some ⟨x,he⟩ else none

def attempt (x : Trial v) : List (MapAt v) :=
  (screen v x).toList.filterMap fun y => y.output v.D s hs

theorem try_eq (h : perfect v s hs B u) :
    retained v s hs B u = attempt v s hs (trial v s hs B u h) := by
  unfold retained Candidate.filter
  rw [dite_eq_left (show u.upper.group ≤ _ from h)]
  rfl

theorem reject (h : ¬ perfect v s hs B u) : retained v s hs B u = [] := by
  unfold retained Candidate.filter
  rw [dite_eq_right (show ¬ u.upper.group ≤ _ from h)]
  rfl

theorem accept (x : Trial v) (h : IsSimpleGroup x.S) :
    attempt v s hs x = ((⟨x,h⟩ : Hit v).output v.D s hs).toList := by
  rw [attempt,screen,dite_eq_left h]
  change [⟨x,h⟩].filterMap (fun y : Hit v => y.output v.D s hs) = _
  rw [List.filterMap_cons]
  cases (⟨x,h⟩ : Hit v).output v.D s hs <;> rfl

theorem discard (x : Trial v) (h : ¬ IsSimpleGroup x.S) :
    attempt v s hs x = [] := by
  rw [attempt,screen,dite_eq_right h]
  rfl

end One

def Project : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → Atom.View) (s : ∀ a, List (v a).G)
    (hs : ∀ a, listGroup (s a) = ⊤) (x : ∀ a, Hit (v a)),
    Num Γ (fun a => (v a).n) → Shown Γ v s →
    Nonprincipal.Given Γ v (fun a => (x a).lower) →
    Nonprincipal.Given Γ v (fun a => (x a).upper) →
    Visible Γ v s (fun a => ((x a).output (v a).D (s a) (hs a)).toList)

variable (run : Project) {α : Type} {Γ : Context α} (v : α → Atom.View)
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (hn : Num Γ (fun a => (v a).n)) (hg : Shown Γ v s)

include run hn hg

theorem screen_rows (x : ∀ a, Trial (v a))
    (hb : Nonprincipal.Given Γ v (fun a => (x a).lower))
    (hu : Nonprincipal.Given Γ v (fun a => (x a).upper))
    (ha : Scan.Table Γ (fun a => (v a).act (x a).seed.val)) :
    Visible Γ v s (fun a => attempt (v a) (s a) (hs a) (x a)) := by
  refine branch (simple v x hn hb hu ha) ?_ ?_
  · let e := @Subtype.val α (fun a => IsSimpleGroup (x a).S)
    have h := run (Γ := Γ.reindex e) (fun z => v (e z)) (fun z => s (e z))
      (fun z => hs (e z)) (fun z => ⟨x (e z),z.property⟩)
      (hn.reindex e) (Word.reindex hg e) (Word.reindex hb e) (Word.reindex hu e)
    exact change_list h (fun z => (accept _ _ _ _ z.property).symm)
  exact change_list (empty _ _) (fun z => (discard _ _ _ _ z.property).symm)

theorem retained_rows (B : ∀ a, NodeAt (v a)) (u : ∀ a, (B a).Head)
    (hb : Nonprincipal.Given Γ v B)
    (hu : Nonprincipal.Given Γ v (fun a => (u a).upper))
    (ha : Scan.Table Γ (fun a => (v a).act (u a).seed)) :
    Visible Γ v s (fun a => retained (v a) (s a) (hs a) (B a) (u a)) := by
  have hw := Nonprincipal.derivedOver v s hs B (fun a => (u a).upper) hn hg hb hu
  have hp : Num Γ (fun a => bit (perfect (v a) (s a) (hs a) (B a) (u a))) :=
    Nonprincipal.included v _ _ hn hu hw
  refine branch hp ?_ ?_
  · let e := @Subtype.val α (fun a => perfect (v a) (s a) (hs a) (B a) (u a))
    have h := screen_rows run (Γ := Γ.reindex e) (fun z => v (e z)) (fun z => s (e z))
      (fun z => hs (e z)) (hn.reindex e) (Word.reindex hg e)
      (fun z => trial _ _ _ _ _ z.property) (Word.reindex hb e)
      (Word.reindex hu e) (Word.reindex ha e)
    exact change_list h (fun z => (try_eq _ _ _ _ _ z.property).symm)
  exact change_list (empty _ _) (fun z => (reject _ _ _ _ _ z.property).symm)

theorem emit_rows (B : ∀ a, NodeAt (v a)) (hb : Nonprincipal.Given Γ v B) :
    Visible Γ v s (fun a => emit (v a) (s a) (hs a) (B a)) := by
  refine branch (halt v s B hn hg hb) ?_ ?_
  · exact change_list (empty _ _) (fun z => by rw [emit,dite_eq_left z.property])
  let e := @Subtype.val α (fun a => ¬ (B a).includes (v a).D (s a))
  have hu := Nonprincipal.oneStep (Γ := Γ.reindex e) (fun z => v (e z))
    (fun z => s (e z)) (fun z => hs (e z)) (fun z => B (e z))
    (fun z => proper _ _ _ z.property) (hn.reindex e) (Word.reindex hg e) (Word.reindex hb e)
  have h := retained_rows run (Γ := Γ.reindex e) (fun z => v (e z)) (fun z => s (e z))
    (fun z => hs (e z)) (hn.reindex e) (Word.reindex hg e)
    (fun z => B (e z)) _ (Word.reindex hb e) hu.1 hu.2
  exact change_list h (fun z => by rw [emit,dite_eq_right z.property])

end GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate
