module

public import GIMachine.First.Atom.General.Selector

@[expose] public section

/-!
# Semantic state for quotient exposure

The homomorphism, its target, the descent bound and the selected lift
belong to the specification. Only the degree, two visible lists and
the selector parameter occur in the input word.
-/

noncomputable section

namespace GI.RAM.First.Atom.General

open GI.Service

structure Query where
  v : View
  s : List v.G
  hs : listGroup s = ⊤
  T : Type
  [group : Group T]
  φ : v.G →* T
  proper : φ.ker ≠ ⊤
  subnormal : φ.range.IsSubnormal
  t : List v.G
  ht : listGroup t = φ.ker
  fuel : ℕ
  enough : Fintype.card v.X < fuel

attribute [instance] Query.group

namespace Query

variable (q : Query)

def exposed : GI.Service.Exposure q.φ (Fintype.card q.v.X) :=
  q.v.D.exposeAux q.s q.hs q.φ q.proper q.subnormal q.t q.ht q.fuel q.enough

instance nontrivial : Nontrivial q.v.G := by
  by_contra! h
  exact q.proper (top_unique (fun g _ => Subsingleton.elim (1 : q.v.G) g ▸
    q.φ.ker.one_mem))

instance points : Nontrivial q.v.X := q.v.D.nontrivial

def start (v : View) (s : List v.G) (hs : listGroup s = ⊤)
    {T : Type} [Group T] [Nontrivial T] (φ : v.G →* T) (hφ : Function.Surjective φ)
    (t : List v.G) (ht : listGroup t = φ.ker) : Query where
  v := v
  s := s
  hs := hs
  T := T
  φ := φ
  proper := by
    intro he
    obtain ⟨a,ha⟩ := exists_ne (1 : T)
    obtain ⟨g,rfl⟩ := hφ a
    exact ha (MonoidHom.mem_ker.mp (he.symm ▸ Subgroup.mem_top g))
  subnormal := by
    rw [MonoidHom.range_eq_top_of_surjective _ hφ]
    exact Subgroup.IsSubnormal.top
  t := t
  ht := ht
  fuel := Fintype.card v.X + 1
  enough := Nat.lt_succ_self _

end Query

def Selector.valid (C : Selector) {G T : Type} [Group G] [Group T]
    {φ : G →* T} {n : ℕ} (E : GI.Service.Exposure φ n) (d : ℕ) (z : G) : Prop :=
  ∃ y : E.A, C.chosen E d y ∧ E.lift y = z

structure Task (C : Selector) where
  q : Query
  d : ℕ
  z : q.v.G
  ok : C.valid q.exposed d z

end GI.RAM.First.Atom.General
