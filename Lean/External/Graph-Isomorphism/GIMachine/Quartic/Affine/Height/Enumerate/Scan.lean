module

public import GIMachine.Quartic.Affine.Height.Interface
public import GIMachine.Quartic.Affine.Nonprincipal.Head

@[expose] public section

/-!
# Indexing the height scan

Once the current node contains every source generator the iteration
holds that node fixed and emits no further projections. A bounded
iteration to a requested index suffices to replay the earlier steps.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate

open Formula Image GI.Height.Compute GI.Vector.Affine.Search

section Semantics

variable (v : Atom.View) (s : List v.G) (hs : listGroup s = ⊤) (B : NodeAt v)

theorem proper (h : ¬ B.includes v.D s) : B.group ≠ ⊤ :=
  fun hb => h ((B.includes_iff v.D s).mpr (hb ▸ le_top))

def next (B : NodeAt v) : NodeAt v :=
  if h : B.includes v.D s then B
  else (B.oneStep v.D s hs (proper v s B h)).upper

def retained (u : B.Head) : List (MapAt v) :=
  (Candidate.filter v.D s hs B u).toList.filterMap (fun x => x.output v.D s hs)

def emit (B : NodeAt v) : List (MapAt v) :=
  if h : B.includes v.D s then []
  else retained v s hs B (B.oneStep v.D s hs (proper v s B h))

def indexed (i : ℕ) := emit v s hs ((next v s hs)^[i] B)

theorem loop (k : ℕ) (h : Nat.card v.G ≤ 2^k * Nat.card B.group) :
    (GI.Height.Compute.Scan.loop v.D s hs k B h).found.filterMap
      (fun x => x.output v.D s hs) =
    (List.range k).flatMap (indexed v s hs B) := by
  induction k generalizing B with
  | zero => rw [GI.Height.Compute.Scan.loop]; rfl
  | succ k ih =>
    rw [GI.Height.Compute.Scan.loop]
    dsimp only
    split
    next he =>
      have hn : next v s hs B = B := dite_eq_left he
      simp [GI.Height.Compute.Scan.finish,indexed,Function.iterate_fixed hn,emit,he]
    next he =>
      have hn : next v s hs B = (B.oneStep v.D s hs (proper v s B he)).upper :=
        dite_eq_right he
      simp only [GI.Height.Compute.Scan.advance,List.filterMap_append,ih,
        List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
      simp only [indexed,Function.iterate_zero_apply,Function.iterate_succ_apply,hn]
      rw [emit,dite_eq_right he]
      rfl

theorem scan :
    simpleMaps v.D s hs B = (List.range (Fintype.card v.X ^ 2)).flatMap (indexed v s hs B) :=
  loop v s hs B _ _

end Semantics

variable {α : Type} {Γ : Context α} (v : α → Atom.View)
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (B : ∀ a, NodeAt (v a)) (hn : Num Γ (fun a => (v a).n)) (hg : Shown Γ v s)
    (hb : Nonprincipal.Given Γ v B)

include hn hg hb in
theorem halt :
    Num Γ (fun a => bit ((B a).includes (v a).D (s a))) := by
  apply (hg.included hb hn).congr
  intro a
  rw [listGroup_map,listGroup_map,Subgroup.map_le_map_iff_of_injective (v a).faithful,
    (B a).generated,(B a).includes_iff]

include hn hg hb in
theorem advance :
    Nonprincipal.Given Γ v (fun a => next (v a) (s a) (hs a) (B a)) := by
  refine cases_word (halt v s B hn hg hb) ?_ ?_
  · apply Word.congr (Word.reindex hb Subtype.val)
    intro z
    simp only [next,dite_eq_left z.property,Function.comp_def]
  let e := @Subtype.val α (fun a => ¬ (B a).includes (v a).D (s a))
  have hu := Nonprincipal.oneStep (Γ := Γ.reindex e) (fun z => v (e z))
    (fun z => s (e z)) (fun z => hs (e z)) (fun z => B (e z))
    (fun z => proper _ _ _ z.property) (hn.reindex e) (Word.reindex hg e) (Word.reindex hb e)
  apply Word.congr hu.1
  intro z
  simp only [next,dite_eq_right z.property,e]

include hn hg hb in
theorem replay {k : α → ℕ} (hk : Num Γ k) :
    Nonprincipal.Given Γ v (fun a => (next (v a) (s a) (hs a))^[k a] (B a)) := by
  let q := fun a i => (next (v a) (s a) (hs a))^[i] (B a)
  let w := fun a i => (Codec.permutation (v a).n).list.put ((q a i).gens.map (v a).act)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have hd : Num Δ (fun z => (v z.1).n) := hn.pull Prod.fst some (fun _ _ => rfl)
  have hj : Shown Δ (fun z => v z.1) (fun z => s z.1) :=
    Word.pull hg Prod.fst some (fun _ _ => rfl)
  have old : Nonprincipal.Given Δ (fun z => v z.1) (fun z => q z.1 z.2) :=
    Word.input Δ none
  have step : Word Δ (fun z => w z.1 (z.2 + 1)) := by
    apply Word.congr (advance (Γ := Δ) (fun z => v z.1) (fun z => s z.1)
      (fun z => hs z.1) (fun z => q z.1 z.2) hd hj old)
    intro z
    simp only [w,q,Function.iterate_succ_apply']
  have sq := (hn.mul hn).congr (fun a => (pow_two (v a).n).symm)
  apply Word.iterate (v := w) hb hk step (Atom.Probe.space_num hn sq)
  intro a i _
  apply Atom.Probe.list_size
  rw [List.length_map,← (v a).size]
  exact (q a i).short

end GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate
