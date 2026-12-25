module

public import GIMachine.First.Affine.Chart.Seed.Stages
public import GIReduce.Vector.Affine.Principal.Regular

@[expose] public section

/-!
# Ordered regular representations from an image comparison test

The stage representatives live in the faithful source, even if the
range of the homomorphism has no other available numbering. A product
test against each representative locates a unique numbered target.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.First.Affine.Chart.Seed

namespace Regular

section

variable {G L : Type} [Group G] [Group L] [DecidableEq L]
    (q : G →* L) (s : List G) (b : ℕ)

def reps := Sift.stages (SmallImage.regular q) 1 s b

def entry (i : Fin (SmallImage.images q s b).length) :=
  (reps q s b).get (i.cast (List.length_map _))

theorem acts (i : Fin (SmallImage.images q s b).length) :
    (SmallImage.regular q).act 1 (entry q s b i) = (SmallImage.images q s b).get i := by
  have h {α β : Type} (l : List α) (f : α → β) (k : Fin (l.map f).length) :
      f (l.get (k.cast (List.length_map _))) = (l.map f).get k := by
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  exact h (reps q s b) ((SmallImage.regular q).act 1) i

def hit (g : G) (i j : Fin (SmallImage.images q s b).length) :=
  (SmallImage.regular q).act 1 (entry q s b i * g⁻¹) =
    (SmallImage.regular q).act 1 (entry q s b j)

theorem hit_iff [Finite G] (hs : listGroup s = ⊤) (hb : Nat.card q.range ≤ b)
    (g : G) (i j : Fin (SmallImage.images q s b).length) :
    hit q s b g i j ↔ SmallImage.presentation q s b hs hb g i = j := by
  let e := SmallImage.number q s b hs hb
  change _ ↔ e ((SmallImage.regular q).toPerm g (e.symm i)) = j
  rw [← Equiv.eq_symm_apply,RightAction.toPerm_apply,hit,RightAction.act_mul,
    acts,acts]
  rfl

end

variable {α : Type} {Γ : Context α} {m b : α → ℕ}
    {G L : α → Type} [∀ i, Group (G i)] [∀ i, Group (L i)]
    [∀ i, DecidableEq (L i)] [∀ i, Finite (G i)]
    (q : ∀ i, G i →* L i) (s : ∀ i, List (G i)) (f : ∀ i, G i →* Perm (m i))
    (hs : ∀ i, listGroup (s i) = ⊤) (hb : ∀ i, Nat.card (q i).range ≤ b i)
    (hm : Num Γ m)
    (hl : PermList Γ (fun i => (reps (q i) (s i) (b i)).map (f i)))

include hm hl in
omit [∀ i, Finite (G i)] in
theorem read (j : ∀ i, Fin (SmallImage.images (q i) (s i) (b i)).length)
    (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => f i (entry (q i) (s i) (b i) (j i))) :=
  Atom.Probe.get (l := fun i => reps (q i) (s i) (b i)) (f := fun i => f i)
    hl hm (i := fun i => (j i).cast (List.length_map _)) hj

include hs hb hm hl

theorem table (cmp : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => SmallImage.regular (q i)) (fun _ => 1) f)
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => f i (g i))) :
    Scan.Table Γ (fun i => SmallImage.presentation (q i) (s i) (b i) (hs i) (hb i) (g i)) := by
  let n := fun i => (SmallImage.images (q i) (s i) (b i)).length
  have hn : Num Γ n := hl.count.congr fun i => (List.length_map _).trans (List.length_map _).symm
  let k := fun z : Σ i, Fin (n i) => n z.1
  let E := fun z : Σ i, Fin (n i) => entry (q z.1) (s z.1) (b z.1) z.2
  have he : Scan.Table (Γ.bindFin n) (fun z => f z.1 (E z)) :=
    read (Γ := Γ.bindFin n) (b := fun z => b z.1) (fun z => q z.1) (fun z => s z.1)
      (fun z => f z.1) (hm.liftFin n) (hl.liftFin n) Sigma.snd (Num.finIndex Γ n)
  have hx : Scan.Table (Γ.bindFin n) (fun z => f z.1 (E z * (g z.1)⁻¹)) :=
    Word.congr (he.mul ((hg.inv hm).liftFin n) (hm.liftFin n))
      (by intro z; simp only [map_mul,map_inv])
  have hy := Word.pull he (Δ := (Γ.bindFin n).bindFin k)
    (fun z => ⟨z.1.1,z.2⟩) (fun i => i.map some)
    (by intro i z; cases i <;> rfl)
  have ok := cmp ((Γ.bindFin n).bindFin k) (fun z => z.1.1) (some ∘ some)
    (fun _ _ => rfl) (fun z => E z.1 * (g z.1.1)⁻¹) (fun z => E ⟨z.1.1,z.2⟩)
    (hx.liftFin k) hy
  apply Scan.table hn
  apply ((hn.liftFin n).sumFin (f := fun z j =>
    bit (hit (q z.1) (s z.1) (b z.1) (g z.1) z.2 j) * j.val)
    (ok.mul (Num.finIndex (Γ.bindFin n) k))).congr
  rintro ⟨i,j⟩
  have eq := hit_iff (q i) (s i) (b i) (hs i) (hb i) (g i) j
  rw [Finset.sum_eq_single_of_mem (SmallImage.presentation (q i) (s i) (b i)
    (hs i) (hb i) (g i) j) (Finset.mem_univ _)]
  · rw [bit_true ((eq _).mpr rfl),one_mul]
  · intro t _ ne
    rw [bit_false (mt (eq t).mp (Ne.symm ne)),zero_mul]

omit hl in
theorem presentation (hc : Num Γ b) (hg : PermList Γ (fun i => (s i).map (f i)))
    (cmp : GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun i => SmallImage.regular (q i)) (fun _ => 1) f) :
    Num Γ (fun i => (SmallImage.images (q i) (s i) (b i)).length) ∧
    PermList Γ (fun i => (s i).map
      (SmallImage.presentation (q i) (s i) (b i) (hs i) (hb i))) := by
  have bound (i : α) : (reps (q i) (s i) (b i)).length ≤ b i := by
    have h := SmallImage.length (q i) (s i) (hs i) (b i) (hb i)
    rw [SmallImage.images,List.length_map] at h
    exact h.le.trans (hb i)
  have hp := stages (fun i => SmallImage.regular (q i)) (fun _ => 1) f s hm hc hg bound cmp
  have hn := Atom.Probe.count (l := s) (f := fun i => f i) hg
  let n := fun i => (s i).length
  refine ⟨hp.count.congr (fun _ => (List.length_map _).trans (List.length_map _).symm),?_⟩
  apply Atom.Probe.mapTables (l := s)
    (fun i => SmallImage.presentation (q i) (s i) (b i) (hs i) (hb i)) hn
  apply table (Γ := Γ.bindFin n) (b := fun z => b z.1) (fun z => q z.1) (fun z => s z.1)
    (fun z => f z.1) (fun z => hs z.1) (fun z => hb z.1) (hm.liftFin n) (hp.liftFin n)
    _ (fun z => (s z.1).get z.2) (Atom.Probe.entries (l := s) (f := fun i => f i) hg hm)
  intro β Δ e r hr g h hg hh
  exact cmp Δ (fun z => (e z).1) (r ∘ some) (fun i => hr (some i)) g h hg hh

end Regular
end GI.RAM.First.Quartic.Inflation.Affine.Principal
