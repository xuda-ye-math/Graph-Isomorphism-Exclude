module

public import GIMachine.First.Affine.Chart.Seed.Stages
public import GIMachine.First.Image.Saturation
public import GIMachine.First.Seed.Projection
public import GIMachine.First.Quartic.LabelScheme.Profile

@[expose] public section

/-!
# Schreier generators for an orbit identified by equality tests

A cluster subset or a tuple of letters can be much larger than the
faithful permutation domain when enumerated as a whole. The comparisons
below use only the reached images, in their original search order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.LabelScheme.Schreier

open Formula Image Atom Affine.Chart
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {G X : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (X i)]
    {ρ : ∀ i, RightAction (G i) (X i)} {x : ∀ i, X i}
    {f : ∀ i, G i →* Perm (n i)}
    (hm : Seed.Matches Γ ρ x f) (hn : Num Γ n)

omit [∀ i, DecidableEq (X i)] in
include hm in
theorem lift (t : α → ℕ) :
    Seed.Matches (Γ.bindFin t) (fun z => ρ z.1) (fun z => x z.1) (fun z => f z.1) := by
  intro β Θ a r hr
  exact hm Θ (fun b => (a b).1) (fun i => r (some i)) (fun i b => hr (some i) b)

variable (l : ∀ i, List (G i)) (hl : PermList Γ (fun i => (l i).map (f i)))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => f i (g i)))

include hm hn hl hg

theorem hit :
    PermList Γ (fun i => ((l i).find? (fun u =>
      decide ((ρ i).act (x i) u = (ρ i).act (x i) (g i)))).toList.map (f i)) := by
  let t := fun i => (l i).length
  let Q := fun i u => (ρ i).act (x i) u = (ρ i).act (x i) (g i)
  have len := Probe.count (f := fun i => f i) (l := l) hl
  have entry := Probe.entries (f := fun i => f i) (l := l) hl hn
  have test := hm (Γ.bindFin t) Sigma.fst some (fun _ _ => rfl)
    (fun z => (l z.1).get z.2) (fun z => g z.1) entry (hg.liftFin t)
  have keep := Probe.singleIf (p := fun z => Q z.1 ((l z.1).get z.2)) entry test
  have all := Probe.collect (l := l) (fun i a => if Q i a then [f i a] else []) len keep
  apply Word.congr (Probe.first all hn)
  intro i
  have eq := Probe.filter_eq (f i) (l i) (fun u => decide (Q i u))
  simp only [decide_eq_true_eq] at eq
  dsimp only
  rw [← eq, List.head?_map,List.head?_filter]
  change (Codec.permutation _).list.put ((List.find? (fun u => decide (Q i u)) (l i)).map (f i)).toList = (Codec.permutation _).list.put ((List.find? (fun u => decide (Q i u)) (l i)).toList.map (f i))
  cases List.find? (fun u => decide (Q i u)) (l i) <;> rfl

theorem representative :
    Scan.Table Γ (fun i => f i (Sift.representative (ρ i) (x i) (l i) (g i))) := by
  let y := fun i => (l i).find? (fun u => decide ((ρ i).act (x i) u = (ρ i).act (x i) (g i)))
  have found := hit hm hn l hl g hg
  have one := Scan.Table.identity hn
  have chosen : Scan.Table Γ (fun i => f i ((y i).getD 1)) := by
    apply (Word.iteEq found.count (Num.const Γ 0) one found.data).congr
    intro i
    change (if ((y i).toList.map (f i)).length = 0 then _ else
      ((y i).toList.map (f i)).flatMap _) = (Codec.permutation (n i)).put (f i ((y i).getD 1))
    cases y i with
    | none => simp only [Option.getD_none, map_one]; rfl
    | some a =>
      change (if 1 = 0 then _ else (Codec.permutation (n i)).put (f i a) ++ []) = _
      rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0), List.append_nil]
      rfl
  have t : Scan.Table Γ (fun i => f i 1) :=
    Word.congr one (fun i => congrArg (Codec.permutation (n i)).put (map_one (f i)).symm)
  have test := hm Γ id id (fun _ _ => rfl) g (fun _ => 1) hg t
  apply (Word.iteEq test (Num.const _ 1) one chosen).congr
  intro i
  simp only [id_eq,bit_eq,RightAction.act_one,Sift.representative]
  split
  · rw [map_one]
  · rfl

theorem residual :
    Scan.Table Γ (fun i => f i (Sift.residual (ρ i) (x i) (l i) (g i))) := by
  apply Word.congr (hg.mul ((representative hm hn l hl g hg).inv hn) hn)
  intro i
  simp only [Sift.residual, map_mul, map_inv]

theorem row (s : ∀ i, List (G i)) (hs : PermList Γ (fun i => (s i).map (f i))) :
    PermList Γ (fun i => (s i).map (fun u =>
      f i (Sift.residual (ρ i) (x i) (l i) (g i * u)))) := by
  let t := fun i => (s i).length
  let y := fun z : Σ i, Fin (t i) => g z.1 * (s z.1).get z.2
  have entry := Probe.entries (l := s) (f := fun i => f i) hs hn
  have prod : Scan.Table (Γ.bindFin t) (fun z => f z.1 (y z)) := by
    apply Word.congr ((hg.liftFin t).mul entry (hn.liftFin t))
    intro z
    simp only [y,map_mul]
  exact Probe.mapTables (l := s) (fun i u =>
    f i (Sift.residual (ρ i) (x i) (l i) (g i * u)))
    (Probe.count (l := s) (f := fun i => f i) hs)
    (residual (ρ := fun z : Σ i, Fin (t i) => ρ z.1) (x := fun z => x z.1) (f := fun z => f z.1) (fun {β} => lift hm t (β := β)) (hn.liftFin t) (fun z => l z.1) (hl.liftFin t) y prod)

omit hg in
theorem list (s : ∀ i, List (G i)) (hs : PermList Γ (fun i => (s i).map (f i))) :
    PermList Γ (fun i => (Sift.schreierList (ρ i) (x i) (s i) (l i)).map (f i)) := by
  let t := fun i => (l i).length
  have letters : PermList Γ (fun i => (Sift.letters (s i)).map (f i)) := by
    apply Word.congr (hs.letters hn)
    intro i
    simp only [Sift.letters, List.map_append, List.map_map, Function.comp_def, map_inv]
  have rows := row (ρ := fun z : Σ i, Fin (t i) => ρ z.1) (x := fun z => x z.1) (f := fun z => f z.1) (fun {β} => lift hm t (β := β)) (hn.liftFin t) (fun z => l z.1) (hl.liftFin t)
    (fun z => (l z.1).get z.2) (Probe.entries (l := l) (f := fun i => f i) hl hn)
    (fun z => Sift.letters (s z.1)) (letters.liftFin t)
  apply Word.congr (Probe.collect (l := l) (fun i a => (Sift.letters (s i)).map (fun u =>
    f i (Sift.residual (ρ i) (x i) (l i) (a * u))))
    (Probe.count (l := l) (f := fun i => f i) hl) rows)
  intro i
  simp only [Sift.schreierList, List.map_flatMap, List.map_map, Function.comp_def]

end GI.RAM.First.Quartic.LabelScheme.Schreier
