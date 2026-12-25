module

public import GITheory.Position.Build.Levels

@[expose] public section

/-!
# The orbit forest and its numerical data

Only nodes reached from orbit roots participate. Every position has a
smallest reached region, which supplies its terminal observation.
-/

noncomputable section
namespace GI.Position.LocalAction.Plan

universe u v
variable {S : Type u} {X : Type v} [Group S] [Fintype X] {D : Slots S X}
  {R : LocalAction.{u,v,v} D} {t : ℕ}
  (H : Plan R t)

abbrev Index := {P : R.Piece // H.active P}

instance indexFinite : Finite H.Index := by
  classical
  unfold Index Piece
  infer_instance

instance indexFintype : Fintype H.Index := Fintype.ofFinite _

def region (i : H.Index) := i.val.val
def obs (i : H.Index) := (H.choose i.val).obs
def weight (i : H.Index) := (H.choose i.val).w

theorem parent (i : H.Index) : (H.obs i).C = ⊤ ∨
    ∃ j, H.region i ⊂ H.region j ∧ (H.obs j).silent ≤ (H.obs i).C := by
  have he := (H.choose i.val).domain
  unfold obs
  rw [he]
  obtain ⟨n,h⟩ := i.property
  cases n with
  | zero =>
    obtain ⟨x,hx⟩ := h
    left
    rw [← hx]
    exact R.orbit_root x
  | succ n =>
    obtain ⟨P,hp,hi⟩ := h
    exact Or.inr ⟨⟨P,n,hp⟩,(H.choose P).strict i.val hi,(H.choose P).silent i.val hi⟩

theorem terminal (x : X) :
    ∃ i, x ∈ H.region i ∧ (H.obs i).silent ≤ D.idle x := by
  classical
  let s := Finset.univ.filter (fun i => x ∈ H.region i)
  have h : s.Nonempty := ⟨⟨R.root x,H.first x⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.orbit_self _⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image s (fun j => (H.region j).card) h
  have hx := (Finset.mem_filter.mp hi).2
  refine ⟨i,hx,?_⟩
  rcases (H.choose i.val).split x hx with he | ⟨P,hp,hx'⟩
  · exact he
  · have hlt := Finset.card_lt_card ((H.choose i.val).strict P hp)
    exact False.elim (hlt.not_ge (hm ⟨P,H.next i.property hp⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx'⟩)))

def forest : Forest.{u,v,v,v} D H.Index where
  region := H.region
  obs := H.obs
  nested i j hn := H.nested i.property j.property (fun he => hn (Subtype.ext he))
  parent := H.parent
  leaf := H.terminal

def kids (i : H.Index) : Finset H.Index :=
  (H.choose i.val).kids.attach.map
    ⟨fun q : (H.choose i.val).kids => (⟨q.val,H.next i.property q.property⟩ : H.Index),
     fun _ _ he => Subtype.ext (congrArg (fun x : H.Index => x.val) he)⟩

theorem mem_kids (i j : H.Index) : j ∈ H.kids i ↔ j.val ∈ (H.choose i.val).kids := by
  rw [kids, Finset.mem_map]
  constructor
  · rintro ⟨q,_,rfl⟩
    exact q.property
  · intro h
    exact ⟨⟨j.val,h⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

theorem kids_card (i : H.Index) : (H.kids i).card = (H.choose i.val).kids.card := by
  rw [kids, Finset.card_map, Finset.card_attach]

def prices : H.forest.Pricing H.weight t where
  child := H.kids
  unique i j hn := by
    apply Finset.disjoint_left.mpr
    intro k hk hl
    exact hn (Subtype.ext (H.unique i.property j.property
      ((H.mem_kids i k).mp hk) ((H.mem_kids j k).mp hl)))
  rows i := by
    rw [H.kids_card i]
    rcases (H.choose i.val).prices with h | ⟨e,ha,he,hm,hf,hq,hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨e,ha,he,hm,fun j hj => hf _ ((H.mem_kids _ _).mp hj), hq,hc⟩

theorem allows : H.forest.Allows R H.weight := fun i => (H.choose i.val).allows

end GI.Position.LocalAction.Plan
