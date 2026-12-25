module

public import GIMachine.Quartic.Affine.Height.Interface
public import GIMachine.First.Atom.General.Result

@[expose] public section

/-!
# Reading a predicate on the exposed group

A selector chooses the identity for a true predicate and the faithful
atom otherwise. The resulting lift lies in the supplied kernel exactly
when the predicate holds. This allows a bounded sequence of queries
to read the ordered presentation of the exposed action.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate

open Formula Image GI.Height.Compute GI.Vector.Affine.Search

abbrev Test := ∀ v : Atom.View, List v.G → ℕ → Prop

def Effective (P : Test) : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → Atom.View) (s : ∀ a, List (v a).G) (d : α → ℕ),
    Num Γ (fun a => (v a).n) → Shown Γ v s → Num Γ d →
    Num Γ (fun a => bit (P (v a) (s a) (d a)))

def answer (P : Test) (v : Atom.View) [Nontrivial v.G] (s : List v.G)
    (hs : listGroup s = ⊤) (d : ℕ) : v.G := by
  classical
  exact if P v s d then 1 else (v.D.faithfulAtom s hs).val

theorem answer_one (P : Test) (v : Atom.View) [Nontrivial v.G] (s : List v.G)
    (hs : listGroup s = ⊤) (d : ℕ) : answer P v s hs d = 1 ↔ P v s d := by
  unfold answer
  split
  · exact iff_of_true rfl ‹_›
  exact iff_of_false (v.D.faithfulAtom s hs).property.1 ‹_›

def signal (P : Test) (hp : Effective P) : Atom.General.Selector where
  accept v _ s hs d y := answer P v s hs d = y
  compute v _ s hs d y hy hn hg hd := by
    apply Word.congr (Word.iteEq (hp v s d hn hg hd) (Num.const _ 1)
      (Scan.Table.identity hn) (Atom.faithful v s hs hn hg))
    intro a
    simp only [bit_eq, ← hy a, answer]
    by_cases ht : P (v a) (s a) (d a) <;> simp [ht]

abbrev model (v : Atom.View) (s : List v.G) (hs : listGroup s = ⊤)
    {T : Type} [Group T] [Nontrivial T] (φ : v.G →* T) (hφ : Function.Surjective φ)
    (t : List v.G) (ht : listGroup t = φ.ker) :=
  v.D.expose s hs φ hφ t ht

abbrev view {G T : Type} [Group G] [Group T] {φ : G →* T} {n : ℕ}
    (E : GI.Service.Exposure φ n) := Atom.View.ofDomain E.domain

theorem mem_lift {G T : Type} [Group G] [Group T] {φ : G →* T} {n : ℕ}
    (E : GI.Service.Exposure φ n) (y : E.A) :
    E.lift y ∈ φ.ker ↔ y = 1 := by
  obtain ⟨f, hf, _, he⟩ := E.correct
  rw [MonoidHom.mem_ker,he,← map_one f,hf.eq_iff]

variable {α : Type} {Γ : Context α}
    (v : α → Atom.View) (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    {T : α → Type} [∀ a, Group (T a)] [∀ a, Nontrivial (T a)]
    (φ : ∀ a, (v a).G →* T a) (hφ : ∀ a, Function.Surjective (φ a))
    (t : ∀ a, List (v a).G) (ht : ∀ a, listGroup (t a) = (φ a).ker)
    (hn : Num Γ (fun a => (v a).n)) (hg : Shown Γ v s) (hu : Shown Γ v t)

include hn hg hu in
theorem query (P : Test) (hp : Effective P) (d : α → ℕ) (hd : Num Γ d) :
    Num Γ (fun a =>
      let E := model (v a) (s a) (hs a) (φ a) (hφ a) (t a) (ht a)
      bit (P (view E) E.gens (d a))) := by
  let E := fun a => model (v a) (s a) (hs a) (φ a) (hφ a) (t a) (ht a)
  let y := fun a => @answer P (view (E a)) (E a).nontrivial
    (E a).gens (E a).generated (d a)
  have h := Atom.General.select (signal P hp) v s hs φ hφ t ht d y (fun _ => rfl) hn hg hu hd
  apply (hu.member h hn).congr
  intro a
  dsimp only
  rw [listGroup_map,Subgroup.mem_map_iff_mem (v a).faithful,ht]
  exact congrArg bit (propext ((mem_lift (E a) (y a)).trans
    (@answer_one P (view (E a)) (E a).nontrivial (E a).gens (E a).generated (d a))))

end GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate
