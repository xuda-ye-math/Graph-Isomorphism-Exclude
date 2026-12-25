module

public import GIE.Backend.Cover

@[expose] public section

/-! # The three explicit transports on the original acting group -/

namespace GIE

open GI GI.FiniteAlgebra.Transport GI.LogSquared.Explicit

variable {G : Type} [Group G] {v t n : ℕ}

structure Cells (G : Type) [Group G] (n : ℕ) where
  rows : RightAction G (Fin n)
  get : Fin n → Fin n → Option (GeneratorCoset G)
  law : Compatible rows (fun i j => answers (get i j))

def Cells.solutions (c : Cells G n) := Matches c.rows (fun i j => answers (c.get i j))

noncomputable section

namespace Acting

variable (D : Acting G v t)

def descend (a : RightAction G (Fin n)) := a.comap D.send.symm.toMonoidHom

theorem descends (a : RightAction G (Fin n)) (i : Fin n) (g : G) :
    (D.descend a).act i (D.send g) = a.act i g :=
  congrArg (a.act i) (D.send.symm_apply_apply g)

theorem compatible (c : Cells G n) :
    Compatible (D.descend c.rows) (fun i j => projected D.cover (D.pack (c.get i j))) := by
  constructor
  · intro i j g h
    obtain ⟨g,rfl⟩ := D.send.surjective g
    exact (D.descends _ _ _).trans (c.law.moves ((D.unpack _ _).mp h))
  · intro i i' j j' g h k hg hh hk
    obtain ⟨g,rfl⟩ := D.send.surjective g
    obtain ⟨h,rfl⟩ := D.send.surjective h
    obtain ⟨k,rfl⟩ := D.send.surjective k
    rw [← map_inv,← map_mul,← map_mul,D.unpack]
    exact c.law.ternary ((D.unpack _ _).mp hg) ((D.unpack _ _).mp hh) ((D.unpack _ _).mp hk)

structure Problem (D : Acting G v t) (X : Set G) where
  request : Request D.cover
  exact : ∀ g, D.send g ∈ request.solutions ↔ g ∈ X

def table (c : Cells G n) : D.Problem c.solutions where
  request := .table n (D.descend c.rows) (fun i j => D.pack (c.get i j)) (D.compatible c)
  exact g := by
    simp only [Request.solutions,Matches,Set.mem_ofPred_eq,Cells.solutions,D.descends,D.unpack]

def strings (a : RightAction G (Fin n)) (x y : Fin n → Bits) :
    D.Problem {g | ∀ i, x i = y (a.act i g)} where
  request := .strings n (D.descend a) x y
  exact g := by simp only [Request.solutions,Set.mem_ofPred_eq,D.descends]

def intersect (a b : GeneratorCoset G) : D.Problem (a.solutions ∩ b.solutions) where
  request := .intersection (a.project D.number.toMonoidHom) (b.project D.number.toMonoidHom)
  exact g := and_congr (D.unpack (some a) g) (D.unpack (some b) g)

theorem image_list (a : RightAction G (Fin n)) :
    D.cover.generators.map (fun g => (D.descend a).toPerm (D.cover.project g)) =
      D.gens.map a.toPerm := by
  change (D.gens.map D.number).map _ = _
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  change (D.descend a).toPerm (D.send g) = a.toPerm g
  ext i
  rw [RightAction.toPerm_apply,RightAction.toPerm_apply,← map_inv,D.descends]

end Acting
end
end GIE
