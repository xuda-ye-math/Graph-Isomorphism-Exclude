module

public import GIMachine.Quartic.Affine.Induced.Rows
public import GIReduce.Bound.Ordinary.TopPrincipal.Request
public import GIMachine.Quartic.Elimination.Span
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Degenerate cells in the induced grid

If both projected vectors vanish, every element of the child group is
an answer. The reported list is the same compressed list as in the
semantic query. If just one vector vanishes there is no answer.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

section

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m}

def view (v : Descent.View M u) (C : M.Restriction) :
    Descent.View C.child (u.comp C.embed) where
  e := v.e
  points := by rw [C.points,v.points]
  action g y := by rw [C.compatible]; exact v.action _ _

open scoped Classical in
def shortCut [DecidableEq P] (M : GI.Vector.Affine.Frame.{0,0,0} p P d) (x y : M.V) :=
  if x = 0 ∧ y = 0 then M.everything else M.reject

theorem singular [DecidableEq P] (M : GI.Vector.Affine.Frame.{0,0,0} p P d)
    {x y : M.V} (h : x = 0 ∨ y = 0) :
    M.onePair x y = .done (shortCut M x y) := by
  rcases h with h|h
  · by_cases e : y = 0 <;> simp [shortCut,GI.Vector.Affine.Frame.onePair,h,e]
  by_cases e : x = 0 <;> simp [shortCut,GI.Vector.Affine.Frame.onePair,h,e]

theorem regular [DecidableEq P] (M : GI.Vector.Affine.Frame.{0,0,0} p P d)
    {x y : M.V} (hx : x ≠ 0) (hy : y ≠ 0) :
    M.onePair x y = .ask ⟨x,y,hx,hy⟩ (fun z => .done (M.clip z)) := by
  simp only [GI.Vector.Affine.Frame.onePair,dite_eq_right hx,dite_eq_right hy]

end

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {C : ∀ a, (M a).Restriction}

variable (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))

include h v

theorem allElements :
    Word Γ (fun i => Solvable.reply (u i) (M i).everything.data) := by
  have hg := h.perms.compressed h.degree
  have hi := Scan.Table.identity h.degree
  apply ((Word.bit Γ true).append (Word.append hg hi)).congr
  intro i
  change true :: ((Codec.permutation (m i)).list.put (compressGenerators ((M i).gens.map (u i)))
    ++ (Codec.permutation (m i)).put 1) = true ::
    ((Codec.permutation (m i)).list.put (((M i).domain.reduce (M i).gens).map (u i)) ++
     (Codec.permutation (m i)).put (u i 1))
  have he : compressGenerators ((M i).gens.map (u i)) =
      ((M i).domain.reduce (M i).gens).map (u i) :=
    Window.compress_map (u i) (v i).faithful (M i).domain.member_iff
      groupMember_spec (M i).gens
  rw [he,map_one]

variable (y z : ∀ a, (M a).V)
    (hy : Word Γ (fun i => Elimination.row (M i).coords.tests (y i)))
    (hz : Word Γ (fun i => Elimination.row (M i).coords.tests (z i)))

include hy hz

omit h v [∀ a, DecidableEq (P a)] in
theorem anyZero : Num Γ (fun i => bit (y i = 0 ∨ z i = 0)) := by
  have a := Elimination.vanishes (p := p) (V := fun i => (M i).V) (fun i => (M i).coords) y hy
  have b := Elimination.vanishes (p := p) (V := fun i => (M i).V) (fun i => (M i).coords) z hz
  apply (bit_not (bit_and (bit_not a) (bit_not b))).congr
  intro i
  exact congrArg bit (propext (not_or.symm.not.trans not_not))

theorem shortReply :
    Word Γ (fun i => Solvable.reply (u i) (shortCut (M i) (y i) (z i)).data) := by
  have a := Elimination.vanishes (p := p) (V := fun i => (M i).V) (fun i => (M i).coords) y hy
  have b := Elimination.vanishes (p := p) (V := fun i => (M i).V) (fun i => (M i).coords) z hz
  apply (Word.iteEq (bit_and a b) (Num.const Γ 1) (allElements h v) (Word.bit Γ false)).congr
  intro i
  simp only [shortCut]
  by_cases hw : y i = 0 ∧ z i = 0
  · rw [ite_eq_left hw,ite_eq_left (bit_true hw)]
  rw [ite_eq_right hw,ite_eq_right (mt (bit_eq _).mp hw)]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Induced
