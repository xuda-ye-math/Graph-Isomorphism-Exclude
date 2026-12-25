module

public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# Lifts supported on a single simple factor

A normal subgroup seen on one coordinate projects onto it. Intersecting
with the kernels of the other coordinates preserves that full image,
since the coordinate group is perfect.
-/

namespace GI.Vector.Source.FactorTests

variable {I G : Type} [Group G] {T : I → Type} [∀ i, Group (T i)]
    (f : G →* ∀ i, T i) (i : I)

def coordinate : G →* T i := (Pi.evalMonoidHom T i).comp f

def isolated : Subgroup G := ⨅ j, ⨅ _ : j ≠ i, (coordinate f j).ker

theorem mem_isolated (g : G) : g ∈ isolated f i ↔ ∀ j, j ≠ i → f g j = 1 := by
  simp only [isolated, Subgroup.mem_iInf, MonoidHom.mem_ker, coordinate,
    MonoidHom.comp_apply, Pi.evalMonoidHom_apply]

variable {f} (hf : Function.Surjective f)

include hf

theorem one_coordinate (a : T i) : ∃ g ∈ isolated f i, f g i = a := by
  classical
  obtain ⟨g,hg⟩ := hf (Pi.mulSingle i a)
  refine ⟨g, (mem_isolated f i g).mpr ?_, ?_⟩
  · intro j hj
    rw [hg, Pi.mulSingle_eq_of_ne hj]
  · rw [hg, Pi.mulSingle_eq_same]

theorem coordinate_onto : Function.Surjective (coordinate f i) := by
  intro a
  obtain ⟨g,_,h⟩ := one_coordinate i hf a
  exact ⟨g,h⟩

variable [∀ j, IsSimpleGroup (T j)] [∀ j, Group.IsPerfect (T j)]

theorem visible (K : Subgroup G) (hn : K.Normal) (hk : ¬ K ≤ f.ker) :
    ∃ i, ∀ a : T i, ∃ g ∈ K, g ∈ isolated f i ∧ f g i = a := by
  classical
  obtain ⟨g,hg,hg'⟩ := Set.not_subset.mp hk
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show f g ≠ 1 from hg')
  have hK : K.map (coordinate f i) = ⊤ := by
    apply (hn.map _ (coordinate_onto i hf)).eq_bot_or_eq_top.resolve_left
    exact fun h => hi ((Subgroup.map_eq_bot_iff _).mp h hg)
  have hi' : (isolated f i).map (coordinate f i) = ⊤ :=
    top_unique (fun a _ => one_coordinate i hf a)
  have : (isolated f i).Normal := Subgroup.normal_iInf_normal
    (fun j => Subgroup.normal_iInf_normal (fun _ => (coordinate f j).normal_ker))
  have hfull := GI.Simple.map_inf (coordinate f i) K (isolated f i) hK hi'
  refine ⟨i,fun a => ?_⟩
  have h : a ∈ (K ⊓ isolated f i).map (coordinate f i) := hfull.symm ▸ Subgroup.mem_top _
  obtain ⟨x,hx,he⟩ := Subgroup.mem_map.mp h
  exact ⟨x,hx.1,hx.2,he⟩

end GI.Vector.Source.FactorTests
