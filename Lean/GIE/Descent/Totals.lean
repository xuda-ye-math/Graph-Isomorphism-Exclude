module

public import GIE.Labels.Port
public import GIE.Tuples.Translate

@[expose] public section

/-! # Coarsening a finite distribution without expanding binary multiplicities -/

noncomputable section
namespace GIE.Descent

open GI GIE.Labels GI.FiniteAlgebra.Transport Equiv

variable {b : ℕ} {R J : Subgroup (Map b)} {f g : Map b}
  {X Y Z : List (Row b)}

open scoped Classical

variable {A B : Type}

def total (X : List (Row b)) (F : Row b → A) (y : A) : ℕ :=
  (X.map fun x => if F x = y then x.weight else 0).sum

def Equal (X Y : List (Row b)) (F G : Row b → A) : Prop :=
  ∀ y, total X F y = total Y G y

theorem contribute {F : Row b → A} {x : Row b} (h : x ∈ X) (v : 0 < x.weight) :
    0 < total X F (F x) := by
  induction X with
  | nil => contradiction
  | cons y X ih =>
    rw [total,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · rw [ite_eq_left rfl]; exact Nat.add_pos_left v _
    · exact Nat.add_pos_right _ (ih h)

theorem support {F : Row b → A} {y} (h : 0 < total X F y) : ∃ x ∈ X, F x = y := by
  by_contra! e
  have p : total X F y = 0 := by
    have a : (X.map fun x => if F x = y then x.weight else 0) = X.map (fun _ => 0) := by
      apply List.map_congr_left
      exact fun _ w => ite_eq_right (e _ w)
    rw [total,a]; simp
  exact h.ne' p

theorem total_congr {F G : Row b → A} (h : ∀ x ∈ X, F x = G x) :
    total X F = total X G := by
  funext y
  unfold total
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [h _ hx]

theorem by_parts (F : Row b → A) (u : A → B) (z : B) (s : Finset A)
    (h : ∀ x ∈ X, F x ∈ s) :
    total X (u ∘ F) z = ∑ y ∈ s, if u y = z then total X F y else 0 := by
  induction X with
  | nil => simp [total]
  | cons x X ih =>
    have hx := h x List.mem_cons_self
    have l := ih (fun y e => h y (List.mem_cons_of_mem _ e))
    have p (y : A) :
        (if u y = z then total (x::X) F y else 0) =
        (if F x = y then (if u (F x) = z then x.weight else 0) else 0) +
        (if u y = z then total X F y else 0) := by
      by_cases e : F x = y
      · subst y; by_cases a : u (F x) = z <;> simp [a,total]
      · simp [e,total]
    simp_rw [p]
    rw [Finset.sum_add_distrib,← l]
    simp [total,hx]

namespace Equal

variable {F G : Row b → A}

theorem coarsen (a : Equal X Y F G) (u : A → B) : Equal X Y (u ∘ F) (u ∘ G) := by
  intro z
  let s := (X.map F ++ Y.map G).toFinset
  rw [by_parts F u z s (fun x h => by simp [s]; exact .inl ⟨_,h,rfl⟩),
    by_parts G u z s (fun x h => by simp [s]; exact .inr ⟨_,h,rfl⟩)]
  simp_rw [a _]

theorem via (a : Equal X Y F G) (u : A → B) {F' G' : Row b → B}
    (x : ∀ r ∈ X, u (F r) = F' r) (y : ∀ r ∈ Y, u (G r) = G' r) :
    Equal X Y F' G' := by
  intro z
  rw [← total_congr (F := u ∘ F) x,← total_congr (F := u ∘ G) y]
  exact a.coarsen u z

end Equal

/-- An equality test on the support suffices. There is no enumeration of the
codomain and the chosen extension is used only to compare finite sums. -/
theorem lift_pair [Nonempty B] {F G : Row b → A} {L M : Row b → B}
    (a : ∀ x ∈ X, ∀ y ∈ X, F x = F y → L x = L y)
    (d : ∀ x ∈ X, ∀ y ∈ Y, F x = G y → L x = M y)
    (e : ∀ x ∈ Y, ∀ y ∈ Y, G x = G y → M x = M y)
    (h : Equal X Y F G) : Equal X Y L M := by
  let p (k : A) (t : B) := (∃ x ∈ X, F x = k ∧ L x = t) ∨ ∃ y ∈ Y, G y = k ∧ M y = t
  have u (k : A) : ∃ t : B, ∀ z, p k z → t = z := by
    by_cases s : ∃ x ∈ X, F x = k
    · obtain ⟨x,hx,rfl⟩ := s
      refine ⟨L x,?_⟩
      rintro _ (⟨y,hy,r,rfl⟩|⟨y,hy,r,rfl⟩)
      · exact a _ hx _ hy r.symm
      · exact d _ hx _ hy r.symm
    by_cases t : ∃ y ∈ Y, G y = k
    · obtain ⟨x,hx,rfl⟩ := t
      refine ⟨M x,?_⟩
      rintro _ (⟨y,hy,r,rfl⟩|⟨y,hy,r,rfl⟩)
      · exact (s ⟨y,hy,r⟩).elim
      · exact e _ hx _ hy r.symm
    exact ⟨Classical.arbitrary B,fun _ w => w.elim
      (fun ⟨x,l,v,_⟩ => (s ⟨x,l,v⟩).elim) (fun ⟨x,l,v,_⟩ => (t ⟨x,l,v⟩).elim)⟩
  choose m hm using u
  exact h.via m (fun x hx => hm _ _ (.inl ⟨x,hx,rfl,rfl⟩))
    (fun y hy => hm _ _ (.inr ⟨y,hy,rfl,rfl⟩))

theorem rekey [Nonempty A] [Nonempty B] {F G : Row b → A} {L M : Row b → B}
    (a : ∀ x ∈ X, ∀ y ∈ X, F x = F y ↔ L x = L y)
    (d : ∀ x ∈ X, ∀ y ∈ Y, F x = G y ↔ L x = M y)
    (e : ∀ x ∈ Y, ∀ y ∈ Y, G x = G y ↔ M x = M y) :
    Equal X Y F G ↔ Equal X Y L M :=
  ⟨lift_pair (fun _ h _ k => (a _ h _ k).mp) (fun _ h _ k => (d _ h _ k).mp)
    (fun _ h _ k => (e _ h _ k).mp),
   lift_pair (fun _ h _ k => (a _ h _ k).mpr) (fun _ h _ k => (d _ h _ k).mpr)
    (fun _ h _ k => (e _ h _ k).mpr)⟩

end GIE.Descent
