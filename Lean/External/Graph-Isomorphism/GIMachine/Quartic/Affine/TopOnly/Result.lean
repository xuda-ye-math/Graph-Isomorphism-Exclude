module

public import GIMachine.Quartic.Affine.TopOnly.Clip
public import GIMachine.Quartic.Affine.TopOnly.Visible
public import GIMachine.Quartic.Affine.Nonprincipal.Tests
public import GIMachine.Quartic.Solvable.Evaluate.Affine

@[expose] public section

/-!
# The top-only decision and return path

The linear test uses a generating set of the kernel. The return path
truncates even an untrusted answer before lifting its generators. A
successful reply is then extended by the kernel and compressed on
the source domain.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.TopOnly

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.First.Affine.Chart.Letters

section One

variable {p d n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {x : Job M} {f : M.G →* Perm n}

theorem lifted_some (t : x.Through f) (b : GeneratorCoset f.range) :
    t.lifted (some b) = some
      ⟨((b.generators.take (n * n)).map t.lift ++ M.domain.reduce (M.lifts f).kernel),
        t.lift b.rep⟩ := by
  change some (⟨(b.generators.take (Fintype.card (Fin n) * Fintype.card (Fin n))).map t.lift ++
    M.domain.reduce (M.lifts f).kernel, t.lift (b.rep * (f.rangeRestrict 1)⁻¹) * 1⟩ :
      GeneratorCoset M.G) = _
  rw [map_one, inv_one, mul_one, mul_one, Fintype.card_fin]

end One

section Formulas

variable {α : Type} {Γ : Context α} {p d m n : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (f : ∀ a, (M a).G →* Perm (n a)) (hn : Num Γ n)
    (ht : PermList Γ (fun a => (M a).gens.map (f a)))

include h v hn ht

theorem test : Num Γ (fun a => bit (Kills (M a).action (f a).ker)) := by
  let l := fun a => (M a).domain.reduce ((M a).lifts (f a)).kernel
  let k := fun a => (l a).length
  have hl := kernel h v f hn ht
  have hg := Atom.Probe.entries (l := l) (f := fun a => u a) hl h.degree
  have he := (h.liftFin k).evaluate (fun z => (v z.1).faithful)
    (fun z => (l z.1).get z.2) hg
  have hk := Atom.Probe.count (l := l) (f := fun a => u a) hl
  have hb : Word Γ (fun a => rows (M a).coords (M a).coords.gens) := h.basis
  apply (every (l := l) (p := fun a g => imageWord (M a) g =
    rows (M a).coords (M a).coords.gens) hk (Principal.equal_num he.1 (hb.liftFin k))).congr
  intro a
  have hs := (M a).linearTest_iff (l a)
  have hs' : listGroup (l a) = (f a).ker := by
    dsimp only [l]
    rw [GI.Service.Domain.reduce_eq, Lifts.kernel_eq, (M a).generated,
      top_inf_eq]
  rw [hs'] at hs
  rw [← hs]
  simp only [Nonprincipal.same_image, GI.Vector.Affine.Frame.linearTest, List.all_eq_true,
    decide_eq_true_eq]

variable (t : ∀ a, (x a).Through (f a))
    (hl : ∀ a z, (t a).lift z = ((M a).lifts (f a)).pick z.val)
    (r : ∀ a, Option (GeneratorCoset (f a).range))
    (hr : Word Γ (fun a => Solvable.reply (f a).range.subtype (r a)))

include hl hr

theorem lifted : Word Γ (fun a => Solvable.reply (u a) ((t a).lifted (r a))) := by
  obtain ⟨hg,hy⟩ := Solvable.parts (fun a => (f a).range.subtype) r hn hr
  let l := fun a => (Solvable.generators (r a)).take (n a * n a)
  have hs : PermList Γ (fun a => (l a).map (f a).range.subtype) := by
    apply Word.congr (takeList hn hg (hn.mul hn))
    intro a
    dsimp only [l]
    rw [List.map_take]
  have hw := (lift_list h v f hn ht t hl l hs).append (kernel h v f hn ht)
  have hz : Scan.Table Γ (fun a => u a ((t a).lift (Solvable.representative (r a)))) := by
    apply Word.congr (pick h v f hn ht (fun a => (Solvable.representative (r a)).val) hy)
    intro a
    dsimp only
    rw [hl]
  have hb := Solvable.absent (fun a => (f a).range.subtype) r hr
  apply (Word.iteEq hb (Num.const Γ 1) (Word.bit Γ false)
    ((Word.bit Γ true).append (Word.append hw hz))).congr
  intro a
  dsimp only [l]
  cases r a with
  | none => rw [ite_eq_left (bit_true rfl)]; rfl
  | some b =>
    rw [ite_eq_right (mt (bit_eq _).mp (Option.some_ne_none b))]
    refine Eq.trans ?_ (congrArg (Solvable.reply (u a)) (lifted_some (t a) b).symm)
    let c := Codec.permutation (m a)
    let s := (b.generators.take (n a * n a)).map (t a).lift
    let k := (M a).domain.reduce ((M a).lifts (f a)).kernel
    let y := c.put (u a ((t a).lift b.rep))
    change true :: (c.list.put (s.map (u a) ++ k.map (u a)) ++ y) =
      true :: (c.list.put ((s ++ k).map (u a)) ++ y)
    rw [List.map_append]

theorem pull : Word Γ (fun a => Solvable.reply (u a) ((t a).pull (r a))) := by
  have hz : Word Γ (fun a => Solvable.reply (Nonprincipal.view (v a)).act
      ((t a).lifted (r a))) :=
    (lifted h v f hn ht t hl r hr).congr fun a => by rw [Nonprincipal.view_act]
  apply (Nonprincipal.shorten (fun a => Nonprincipal.view (v a))
    (fun a => (t a).lifted (r a)) h.degree hz).congr
  intro a
  rw [Nonprincipal.view_act]
  rfl

end Formulas

theorem tests : Tests := by
  intro α Γ p d m n hp P hP he M u x
  exact test (M := M)

theorem pulls : Pulls := by
  intro α Γ p d m n hp P hP he M u x
  exact pull (M := M)

end GI.RAM.First.Quartic.Inflation.Affine.TopOnly
