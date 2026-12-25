module

public import GIReduce.Graph.Recovery.Gadget

@[expose] public section

/-!
# Reading the marked vertices from an arbitrary witness
-/

namespace GI.Recovery.Gadget
open Vertex

variable {n m : ℕ} {G H : SimpleGraph (Fin n)} {f g : Fin m ↪ Fin n}
    (e : graph G f ≃g graph H g)

def readBase (x : Fin n) : Vertex n m → Fin n
  | base y => y
  | _ => x

theorem base_image (x : Fin n) : e (base x) = base (readBase x (e (base x))) := by
  obtain ⟨y,hy⟩ := (original_iff H g _).mp (original_map e (base_original G f x))
  rw [hy]
  rfl

def restrict : Fin n ≃ Fin n where
  toFun x := readBase x (e (base x))
  invFun y := readBase y (e.symm (base y))
  left_inv x := by dsimp only; rw [← base_image e, e.symm_apply_apply]; rfl
  right_inv y := by dsimp only; rw [← base_image e.symm, e.apply_symm_apply]; rfl

theorem base_eq (x : Fin n) : e (base x) = base (restrict e x) :=
  base_image e x

theorem restrict_correct : Correct G H (some (restrict e)) := by
  intro x y
  have h := e.map_adj_iff (v := base x) (w := base y)
  rw [base_eq,base_eq] at h
  exact h.symm

theorem path_not_original (A : SimpleGraph (Fin n)) (a : Fin m ↪ Fin n) (j : Fin (m+1)) :
    ¬ Original (graph A a) (path j) := by simp [original_iff]

theorem path_image (hm : 0 < m) (j : Fin (m+1)) :
    ∃ k, e (path j) = path k := by
  have next : ∃ l, (graph G f).Adj (path j) (path l) := by
    cases j using Fin.cases with
    | zero => exact ⟨⟨1,by omega⟩,Or.inl rfl⟩
    | succ i => exact ⟨i.castSucc,Or.inr rfl⟩
  obtain ⟨l,hl⟩ := next
  have ho (i : Fin (m+1)) : ¬ Original (graph H g) (e (path i)) := by
    intro h
    have h' := original_map e.symm h
    rw [e.symm_apply_apply] at h'
    exact path_not_original G f i h'
  have ha := e.map_adj_iff.mpr hl
  have h₁ := ho j
  have h₂ := ho l
  cases he : e (path j) with
  | path k => exact ⟨k,rfl⟩
  | base x => rw [he] at h₁; exact (h₁ (base_original H g x)).elim
  | pin x b =>
    rw [he] at ha
    cases he' : e (path l) <;> rw [he'] at ha h₂ <;> simp [graph,Edge] at ha
    exact (h₂ (base_original H g _)).elim

theorem zero_thin (A : SimpleGraph (Fin n)) (a : Fin m ↪ Fin n) :
    Thin (graph A a) (path 0) := by
  have only (x : Vertex n m) (h : (graph A a).Adj (path 0) x) :
      ∃ j : Fin (m+1), x = path j ∧ j.val = 1 := by
    cases x with
    | base x =>
      obtain ⟨i,hi,_⟩ := (show ∃ i : Fin m, (0 : Fin (m+1)) = i.succ ∧ x = a i from h)
      exact (Fin.succ_ne_zero i hi.symm).elim
    | pin x b => exact False.elim h
    | path j =>
      change 0 + 1 = j.val ∨ j.val + 1 = 0 at h
      exact ⟨j,rfl,by omega⟩
  intro y z hy hz
  obtain ⟨j,rfl,hj⟩ := only y hy
  obtain ⟨k,rfl,hk⟩ := only z hz
  exact congrArg path (Fin.ext (hj.trans hk.symm))

theorem path_eq (hm : 0 < m) (j : Fin (m+1)) : e (path j) = path j := by
  induction j using WellFounded.induction (measure (fun x : Fin (m+1) => x.val)).wf with
  | h j ih =>
  cases j using Fin.cases with
  | zero =>
    have ht := thin_map e (zero_thin G f)
    obtain ⟨k,hk⟩ := path_image e hm 0
    rw [hk] at ht ⊢
    cases k using Fin.cases with
    | zero => rfl
    | succ i => exact (succ_not_thin H g i ht).elim
  | succ i =>
    have prev := ih i.castSucc (show i.val < i.val + 1 from Nat.lt_succ_self _)
    obtain ⟨k,hk⟩ := path_image e hm i.succ
    have h := e.map_adj_iff.mpr (show (graph G f).Adj (path i.castSucc) (path i.succ)
      from Or.inl rfl)
    rw [prev,hk] at h
    change i.val + 1 = k.val ∨ k.val + 1 = i.val at h
    rcases h with h | h
    · exact hk.trans (congrArg path (Fin.ext h.symm))
    · have hk' := ih k (show k.val < i.val + 1 by omega)
      have bad := e.injective (hk.trans hk'.symm)
      have eq := congrArg Fin.val (Vertex.path.inj bad)
      simp only [Fin.val_succ] at eq
      omega

theorem restrict_marks (i : Fin m) : restrict e (f i) = g i := by
  have h := e.map_adj_iff.mpr (show (graph G f).Adj (path i.succ) (base (f i))
    from ⟨i,rfl,rfl⟩)
  rw [path_eq e (Nat.zero_lt_of_lt i.isLt), base_eq] at h
  simpa [graph,Edge] using h

end GI.Recovery.Gadget
