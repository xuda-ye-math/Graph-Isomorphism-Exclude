module

public import GIReduce.Abelian.Types.Answer
public import GITheory.Abelian.Types.SynchronizedSource

@[expose] public section

/-!
# Recover the whole coset of synchronized lifts

Each generator retains its actual permutation lifts on the supporting
points. In this representation the denominator is automatically included
in the source kernel, even without a separate linear-kernel calculation.
-/

namespace GI.Abelian.Types.Projection.Recovery

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    {p : Projection H Q} (L : p.Recovery) (ρ : LinearRight F G V)

variable (M : Index ρ H → Index ρ H → Option (GeneratorCoset G))
    (x y : V)

variable [Finite V] [Fintype (Index ρ H)] [DecidableEq (Index ρ H)]
    (rows : List (Index ρ H)) (t : Option (GeneratorCoset Q))

def pack (q : Q) : p.synchronized ρ :=
  p.pack ρ q (fun a => L.select (chosen p ρ M q a) q)
    (fun a => L.selected_top (chosen p ρ M q a) q)

omit [DecidableEq (Index ρ H)] [Finite V] [Fintype (Index ρ H)] in
theorem pack_top (q : Q) : p.outer ρ (L.pack ρ M q) = q := rfl

omit [DecidableEq (Index ρ H)] in
theorem pack_mem (h : Exact ρ M x y) {q : Q}
    (hq : q ∈ Matches (p.labels ρ) (p.projected ρ x y)) :
    (p.vectors ρ).act x (L.pack ρ M q) = y :=
  L.lift_mem ρ M x y h hq

def singles (q : Q) : List (p.synchronized ρ) :=
  rows.flatMap fun a => (L.kernel (chosen p ρ M q a)).map (p.single ρ a)

theorem singles_map (q : Q) :
    (L.singles ρ M rows q).map (p.denote ρ) = L.patches ρ M rows q := by
  rw [singles,patches,List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  rw [List.map_map]
  rfl

theorem singles_eq (h : Exact ρ M x y) (hr : ∀ a, a ∈ rows) (q : Q)
    (hq : q ∈ Matches (p.labels ρ) (p.projected ρ x y)) :
    listGroup (L.singles ρ M rows q) = (p.vectors ρ).stabilizer x ⊓ (p.outer ρ).ker := by
  let s := fun a => L.kernel (chosen p ρ M q a)
  have hg (a : Index ρ H) (g : H) :
      g ∈ listGroup (s a) ↔ ρ.act g.val (column a x).val = (column a x).val :=
    L.local_kernel (h a _) (hq a) g
  apply le_antisymm
  · intro z hz
    have he : (listGroup (L.singles ρ M rows q)).map (p.denote ρ) =
        p.source ρ x ⊓ (p.top ρ).ker := by
      rw [← listGroup_map,L.singles_map,L.patches_eq ρ M x y rows q h hq hr]
    exact he.le ⟨z,hz,rfl⟩
  · apply p.kernel_le
    intro a g he
    have hs : listGroup (s a) ≤ (listGroup (L.singles ρ M rows q)).comap (p.single ρ a) := by
      apply (Subgroup.closure_le _).mpr
      intro z hz
      exact Subgroup.subset_closure (List.mem_flatMap.mpr ⟨a,hr a,List.mem_map.mpr ⟨z,hz,rfl⟩⟩)
    exact hs ((hg a g).mpr he)

def synchronize : Option (GeneratorCoset (p.synchronized ρ)) :=
  t.map fun c => complete c (L.pack ρ M) (L.singles ρ M rows c.rep)

theorem synchronize_length (m n : ℕ)
    (h : ∀ a b u, M a b = some u → u.generators.length ≤ m)
    (ht : ∀ c, t = some c → c.generators.length ≤ n)
    (u : GeneratorCoset (p.synchronized ρ)) (hu : L.synchronize ρ M rows t = some u) :
    u.generators.length ≤ n + rows.length * (m + L.extra) := by
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hu
  rw [completion_length,← List.length_map (f := p.denote ρ) (as := L.singles ρ M rows c.rep),
    L.singles_map]
  exact Nat.add_le_add (ht c hc) (L.patches_length ρ M rows c.rep m h)

theorem synchronize_eq (h : Exact ρ M x y) (hr : ∀ a, a ∈ rows)
    (ht : (GeneratorCoset.interpret t).solutions = p.top ρ '' p.seek ρ x y) :
    (GeneratorCoset.interpret (L.synchronize ρ M rows t)).solutions =
      {z | (p.vectors ρ).act x z = y} := by
  rw [← p.image_seek] at ht
  cases t with
  | none =>
    symm
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact Set.notMem_empty _ (ht.ge ⟨z,hz,rfl⟩)
  | some c =>
    have ht' : c.solutions = Matches (p.labels ρ) (p.projected ρ x y) :=
      ht.trans ((p.image_seek ρ x y).trans (p.projection_eq ρ x y))
    exact completion c (L.pack ρ M) _ (p.outer ρ) (p.vectors ρ) x y ht
      (fun q hq => ⟨L.pack_top ρ M q,L.pack_mem ρ M x y h (ht'.le hq)⟩)
      (L.singles_eq ρ M x y rows h hr c.rep (ht'.le (mem_rightSet_self _ _)))

end GI.Abelian.Types.Projection.Recovery
