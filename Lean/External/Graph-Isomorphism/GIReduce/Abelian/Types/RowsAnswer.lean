module

public import GIReduce.Abelian.Types.RowsKernel
public import GIReduce.Bound.Intersection.Numbered

@[expose] public section

/-!
# A full synchronized coset from one projected table

This construction applies to affine as well as linear components.
The input cells are raw cosets in the original cover. They need only
be correct for the given table, with no oracle for arbitrary rows.
-/

namespace GI.Abelian.Types.Projection.Rows

variable {G Q I : Type*} [Group G] [Group Q] {H : Subgroup G}
    {p : Projection H Q} (S : p.Rows I)

variable (L : p.Recovery) (M : I → I → Option (GeneratorCoset G))

def choose (q : Q) : S.group := S.pack q (fun i => L.select (S.entry M q i) q)
  (fun i => L.selected_top (S.entry M q i) q)

theorem choose_top (q : Q) : S.outer (S.choose L M q) = q := rfl

theorem choose_mem (h : S.Exact M) {q : Q} (hq : q ∈ Matches S.action S.projected) :
    S.choose L M q ∈ S.solutions := by
  intro i
  rw [← h,S.choose_top]
  exact L.selected (by rw [h]; exact hq i)

variable [DecidableEq I] (rows : List I) (t : Option (GeneratorCoset Q))

def answer : Option (GeneratorCoset S.group) :=
  t.map fun c => complete c (S.choose L M) (S.kernels L M rows c.rep)

theorem answer_length (m n : ℕ)
    (h : ∀ i j u, M i j = some u → u.generators.length ≤ m)
    (ht : ∀ c, t = some c → c.generators.length ≤ n)
    (u : GeneratorCoset S.group) (hu : S.answer L M rows t = some u) :
    u.generators.length ≤ n + rows.length * (m + L.extra) := by
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hu
  rw [completion_length]
  exact Nat.add_le_add (ht c hc) (S.kernels_length L M rows c.rep m h)

variable (h : S.Exact M) (hr : ∀ i, i ∈ rows)
    (ht : (GeneratorCoset.interpret t).solutions = Matches S.action S.projected)

include h hr ht in
theorem answer_eq :
    (GeneratorCoset.interpret (S.answer L M rows t)).solutions = S.solutions := by
  cases t with
  | none =>
    symm
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact Set.notMem_empty _ ((ht.trans S.image.symm).ge ⟨z,hz,rfl⟩)
  | some c =>
    exact S.completion c (S.choose L M) _ ht
      (fun q hq => ⟨S.choose_top L M q,S.choose_mem L M h (ht.le hq)⟩)
      (fun hw => S.kernels_eq L M rows h hr hw)

variable {B : Type*} [Group B] (φ : S.group →* B)

def allowed := (S.answer L M rows t).map (GeneratorCoset.project φ)

include h hr ht in
theorem allowed_eq : (GeneratorCoset.interpret (S.allowed L M rows t φ)).solutions =
    φ '' S.solutions := by
  rw [allowed,GI.Faithful.projected_solutions,S.answer_eq L M rows t h hr ht]

include h hr ht in
theorem restore (hφ : ∀ w (hw : w ∈ S.solutions), φ.ker ≤ S.source hw) :
    (φ.comp S.together) ⁻¹' (GeneratorCoset.interpret (S.allowed L M rows t φ)).solutions =
      Matches (S.action.comap p.π) S.table := by
  rw [S.allowed_eq L M rows t h hr ht,S.through φ hφ]

end GI.Abelian.Types.Projection.Rows
