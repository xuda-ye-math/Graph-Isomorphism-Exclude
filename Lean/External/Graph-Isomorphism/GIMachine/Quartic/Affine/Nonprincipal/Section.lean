module

public import GIMachine.First.Atom.General.Result
public import GIMachine.First.Atom.Grow.Closure
public import GIMachine.First.Atom.Probe.Orbit
public import GIReduce.Vector.Affine.Search.Section

@[expose] public section

/-!
# Bounded descent of a solvable section on an ordered faithful domain

Each pass uses only the compressed upper list, the unchanged denominator
and the original ambient generators. The last nontrivial section is held
fixed once its derived subgroup falls inside the denominator.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open Formula Image GI.Vector.Affine GI.ChiefStep

abbrev Level (v : Atom.View) := Search.Node v.G (Fintype.card v.X)

section One

variable (v : Atom.View) (s : List v.G) (hs : listGroup s = ⊤) (B : Level v)

def steady (U : Level v) : Level v :=
  let W := B.derivedOver v.D U s hs
  letI := W.included v.D B
  if W.group ≤ B.group then U else W

theorem descend_eq (k : ℕ) (U : Level v) (h : B.group < U.group)
    (he : Group.IsSolvable (sectionGroup B.group U.group))
    (hc : Nat.card U.group ≤ 2^k) :
    (B.descend v.D s hs k U h he hc).upper = (steady v s hs B)^[k] U := by
  induction k generalizing U with
  | zero =>
    have : Finite v.G := Finite.of_injective _ v.D.faithful
    have hn : Nontrivial U.group :=
      U.group.nontrivial_iff_ne_bot.mpr (bot_lt_iff_ne_bot.mp (bot_le.trans_lt h))
    exact False.elim (Finite.one_lt_card.not_ge hc)
  | succ k ih =>
    rw [Search.Node.descend]
    dsimp only
    split
    next ht =>
      have hfix : steady v s hs B U = U := by
        simp only [steady, ite_eq_left ht]
      exact (Function.iterate_fixed hfix _).symm
    next ht =>
      rw [Function.iterate_succ_apply]
      have hw : steady v s hs B U = B.derivedOver v.D U s hs := by
        simp only [steady, ite_eq_right ht]
      rw [hw]
      exact ih _ _ _ _

def climb (a : v.G) : Level v :=
  let U := B.grow v.D s hs a
  letI := U.included v.D (B.derivedOver v.D U s hs)
  if U.group ≤ (B.derivedOver v.D U s hs).group then U
  else (steady v s hs B)^[Fintype.card v.X ^ 2] U

end One

variable {α : Type} {Γ : Context α} (v : α → Atom.View)
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (B U : ∀ a, Level (v a))

abbrev Given (Γ : Context α) (v : α → Atom.View) (B : ∀ a, Level (v a)) :=
  PermList Γ (fun a => (B a).gens.map (v a).act)

theorem included (hn : Num Γ (fun a => (v a).n))
    (hb : Given Γ v B) (hu : Given Γ v U) :
    Num Γ (fun a => bit ((B a).group ≤ (U a).group)) := by
  apply (hb.included hu hn).congr
  intro a
  rw [listGroup_map, listGroup_map, (B a).generated, (U a).generated,
    Subgroup.map_le_map_iff_of_injective (v a).faithful]

theorem derivedOver (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act))
    (hb : Given Γ v B) (hu : Given Γ v U) :
    Given Γ v (fun a => (B a).derivedOver (v a).D (U a) (s a) (hs a)) := by
  have hw := hg.normal (hu.commutators hu hn) hn
  apply Word.congr ((hb.append hw).compressed hn)
  intro a
  have hmap := Image.normal_map (v a).D.ρ (v a).D.faithful (v a).D.points
    (v a).D.covers (v a).act (v a).faithful (v a).size (s a)
    (NormalList.commutators (U a).gens (U a).gens)
  simp only [Search.Node.derivedOver, Search.Node.derived, Search.Node.join,
    Atom.View.reduce, List.map_append, GI.Service.Domain.normal, hmap,
    Atom.Grow.commutators_map]

theorem grow (g : ∀ a, (v a).G) (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act))
    (hb : Given Γ v B) (ha : Scan.Table Γ (fun a => (v a).act (g a))) :
    Given Γ v (fun a => (B a).grow (v a).D (s a) (hs a) (g a)) := by
  have hw := hg.normal ((PermList.empty (fun a => (v a).n)).cons ha) hn
  apply Word.congr ((hb.append hw).compressed hn)
  intro a
  have hmap := Image.normal_map (v a).D.ρ (v a).D.faithful (v a).D.points
    (v a).D.covers (v a).act (v a).faithful (v a).size (s a) [g a]
  simp only [Search.Node.grow, Atom.View.reduce, List.map_append, GI.Service.Domain.normal,
    hmap, List.map_cons, List.map_nil]

theorem steady_word (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act))
    (hb : Given Γ v B) (hu : Given Γ v U) :
    Given Γ v (fun a => steady (v a) (s a) (hs a) (B a) (U a)) := by
  have hw := derivedOver v s hs B U hn hg hb hu
  have ht := included v _ B hn hw hb
  apply Word.congr (Word.iteEq ht (Num.const Γ 1) hu hw)
  intro a
  by_cases h : ((B a).derivedOver (v a).D (U a) (s a) (hs a)).group ≤ (B a).group
  · simp only [steady, ite_eq_left h, ite_eq_left (bit_true h)]
  simp only [steady, ite_eq_right h, bit_false h, zero_ne_one, ↓reduceIte]

set_option maxHeartbeats 550000 in
theorem descend_word (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act))
    (hb : Given Γ v B) (hu : Given Γ v U) :
    Given Γ v (fun a => (steady (v a) (s a) (hs a) (B a))^[Fintype.card (v a).X ^ 2]
      (U a)) := by
  let q := fun a i => (steady (v a) (s a) (hs a) (B a))^[i] (U a)
  let w := fun a i => (Codec.permutation (v a).n).list.put ((q a i).gens.map (v a).act)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have hd : Num Δ (fun z => (v z.1).n) := hn.pull Prod.fst some (fun _ _ => rfl)
  have hl : Given Δ (fun z => v z.1) (fun z => B z.1) :=
    Word.pull hb Prod.fst some (fun _ _ => rfl)
  have hj : PermList Δ (fun z => (s z.1).map (v z.1).act) :=
    Word.pull hg Prod.fst some (fun _ _ => rfl)
  have old : Given Δ (fun z => v z.1) (fun z => q z.1 z.2) := Word.input Δ none
  have step : Word Δ (fun z => w z.1 (z.2+1)) := by
    apply Word.congr (steady_word (Γ := Δ) (fun z => v z.1) (fun z => s z.1) (fun z => hs z.1)
      (fun z => B z.1) (fun z => q z.1 z.2) hd hj hl old)
    intro z
    simp only [w, q, Function.iterate_succ_apply']
  have hk := (hn.mul hn).congr (fun a => (pow_two (v a).n).symm)
  have hsize : ∀ a i, i ≤ (v a).n^2 →
      (w a i).length ≤ Atom.Probe.space (v a).n ((v a).n^2) := by
    intro a i _
    apply Atom.Probe.list_size
    rw [List.length_map, ← (v a).size]
    exact (q a i).short
  apply Word.congr (Word.iterate (v := w) hu hk step (Atom.Probe.space_num hn hk) hsize)
  intro a
  exact congrArg (w a) (congrArg (fun n => n^2) (v a).size.symm)

theorem climb_word (g : ∀ a, (v a).G) (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act))
    (hb : Given Γ v B) (ha : Scan.Table Γ (fun a => (v a).act (g a))) :
    Given Γ v (fun a => climb (v a) (s a) (hs a) (B a) (g a)) := by
  have hu := grow v s hs B g hn hg hb ha
  have hw := derivedOver v s hs B _ hn hg hb hu
  have ht := included v _ _ hn hu hw
  have hr := descend_word v s hs B _ hn hg hb hu
  apply Word.congr (Word.iteEq ht (Num.const Γ 1) hu hr)
  intro a
  by_cases h : ((B a).grow (v a).D (s a) (hs a) (g a)).group ≤
      ((B a).derivedOver (v a).D ((B a).grow (v a).D (s a) (hs a) (g a)) (s a) (hs a)).group
  · simp only [climb, ite_eq_left h, ite_eq_left (bit_true h)]
  simp only [climb, ite_eq_right h, bit_false h, zero_ne_one, ↓reduceIte]

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
