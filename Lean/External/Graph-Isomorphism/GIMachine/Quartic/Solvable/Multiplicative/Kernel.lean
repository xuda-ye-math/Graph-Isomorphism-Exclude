module

public import GIMachine.Quartic.Solvable.Multiplicative.Merge

@[expose] public section

/-!
# The ordered relation list and the resulting fiber

The first relation is the power of the image generator. Each further
relation compares the corresponding source generator with the lift of
its scalar. Normal closure is computed in the supplied permutation
view, preserving the order of the defining algorithm.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative

open Formula Image Atom GI.FiniteAlgebra.Transport

section

variable {G K : Type} [Group G] [CommGroup K] [DecidableEq K]

def lift (n : ℕ) (s : List G) (f : G →* K) :=
  scalarLift n (imageOrder n (pairs s f)) (imagePair n (pairs s f))

def seeds (n : ℕ) (s : List G) (f : G →* K) :=
  relations (pairs s f) (imagePair n (pairs s f)).1 (imageOrder n (pairs s f)) (lift n s f)

def kernel (v : View) (s : List v.G) (f : v.G →* K) :=
  NormalList.compute v.D.ρ v.D.points s (seeds v.n s f)

theorem result (v : View) (s : List v.G) (f : v.G →* K) (y : K) :
    multiplicative v.D.ρ v.D.points (pairs s f) y =
      if y ^ imageOrder v.n (pairs s f) = 1 then
        some ⟨kernel v s f,lift v.n s f y⟩ else none := by
  unfold multiplicative
  rw [v.size]
  have h : (pairs s f).map Prod.fst = s := by simp [pairs,Function.comp_def]
  simp only [h,kernel,seeds,lift]

theorem accepts [Finite K] (v : View) (s : List v.G) (f : v.G →* K)
    (g : v.G) (hg : g ∈ s) : f g ^ imageOrder v.n (pairs s f) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (input_order_dvd v.n (pairs s f) f (paired s f)
    (killed v f) (g,f g) (List.mem_map_of_mem (f := fun x => (x,f x)) hg))

end

variable {α : Type} {Γ : Context α} {v : α → View} {s : ∀ a, List (v a).G}
    {H : α → Type} [∀ a, CommGroup (H a)] [∀ a, DecidableEq (H a)] [∀ a, Finite (H a)]
    [∀ a, IsCyclic (H a)] {f : ∀ a, (v a).G →* H a} {encode : ∀ a, H a → Bits}
    (I : Inputs Γ v s f encode)

namespace Inputs

include I

theorem seed_list (C : Combine) :
    PermList Γ (fun a => (seeds (v a).n (s a) (f a)).map (v a).act) := by
  let n := fun a => (s a).length
  let u := fun a g => (v a).act (g * (lift (v a).n (s a) (f a) (f a g))⁻¹)
  let J := I.liftFin n
  let y := fun z : Σ a, Fin (n a) => f z.1 ((s z.1).get z.2)
  have lifted : Scan.Table (Γ.bindFin n)
      (fun z => (v z.1).act (lift (v z.1).n (s z.1) (f z.1) (y z))) :=
    J.scalar_lift C y I.images
      (fun z => accepts (v z.1) (s z.1) (f z.1) _ (List.get_mem _ _))
  have raw := (Probe.read v s I.degree I.generators).mul (lifted.inv J.degree) J.degree
  have he : Scan.Table (Γ.bindFin n) (fun z => u z.1 ((s z.1).get z.2)) := by
    apply Word.congr raw
    intro z
    simp only [u,y,map_mul,map_inv]
  have tail := Probe.mapTables (l := s) u I.count he
  have ht : Scan.Table Γ (fun a => (v a).act ((imagePair (v a).n (pairs (s a) (f a))).1 ^
      imageOrder (v a).n (pairs (s a) (f a)))) := I.power_relation
  apply Word.congr (tail.cons ht)
  intro a
  simp only [seeds,relations,pairs,List.map_map,List.map_cons,Function.comp_def,u]

theorem kernel_list (C : Combine) :
    PermList Γ (fun a => (kernel (v a) (s a) (f a)).map (v a).act) := by
  apply Word.congr (I.generators.normal (I.seed_list C) I.degree)
  intro a
  exact congrArg (Codec.permutation _).list.put (normal_map (v a).D.ρ (v a).D.faithful
    (v a).D.points (v a).D.covers (v a).act (v a).faithful (v a).size _ _).symm

theorem run (C : Combine) (y : ∀ a, H a) (hy : Word Γ (fun a => encode a (y a))) :
    Word Γ (fun a => reply (v a).act
      (multiplicative (v a).D.ρ (v a).D.points (pairs (s a) (f a)) (y a))) := by
  let ok := fun a => y a ^ imageOrder (v a).n (pairs (s a) (f a)) = 1
  apply cases_word (P := ok) (I.contains y hy)
  · let e := @Subtype.val α ok
    have rep := (I.reindex e).scalar_lift C (fun z => y (e z)) (hy.reindex e)
      (fun z => z.property)
    have body := Word.append (Word.reindex (I.kernel_list C) e) rep
    apply ((Word.bit _ true).append body).congr
    intro z
    rw [result,ite_eq_left z.property]
    rfl
  apply (Word.bit _ false).congr
  intro z
  rw [result,ite_eq_right z.property]
  rfl

end Inputs

theorem available_of_combine (C : Combine) : Available := by
  intro α Γ v s H _ _ _ _ f y encode D hn hs hf hy
  have I : Inputs Γ v s f encode := ⟨D,hn,hs,hf⟩
  exact I.run C y hy

end GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative
