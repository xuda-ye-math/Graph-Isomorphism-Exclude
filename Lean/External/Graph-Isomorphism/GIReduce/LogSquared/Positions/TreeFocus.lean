module

public import GIReduce.LogSquared.Positions.TreeCommonProof
public import GITheory.LogSquared.Positions.MoveUniversal
public import GITheory.LogSquared.Positions.FamilyCutoff

@[expose] public section

/-!
# Use only the active positions of one covering batch in the separation theorem
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
namespace Focus
variable {G H I : Type} [Group G] [Group H] (A : Named G I)
    (φ : H →* G) (B : Finset I)

def names : Named H B where
  E i := A.E i.val
  V i := A.V i.val
  action i := Movement.pull (A.action i.val) φ

def vector (x : (names A φ B).Vectors) : A.Vectors := ⟨x.1.val,x.2⟩

def form (x : (names A φ B).Forms) : A.Forms := ⟨x.1.val,x.2⟩

def widen (x : (names A φ B).Frame) : A.Frame :=
  (x.1.map (vector A φ B),x.2.map (form A φ B))

theorem allowed {t k : ℕ} (x : (names A φ B).Frame) (hx : (names A φ B).allowed t k x) :
    A.allowed t k (widen A φ B x) := by
  obtain ⟨y,l,hy,hl,hv,rfl⟩ := hx
  refine ⟨widen A φ B y,l.map (vector A φ B),?_,by simpa using hl,?_,?_⟩
  · simpa only [Named.length,widen,List.length_map] using hy
  · rcases hv with rfl|⟨i,hi⟩
    · exact Or.inl rfl
    right
    refine ⟨i.val,?_⟩
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact congrArg Subtype.val (hi u hu)
  · simp only [Named.attach,widen,List.map_append]

variable [DecidableEq I]

theorem tags (x : (names A φ B).Frame) :
    FrameTree.tags (A := A) (widen A φ B x) ⊆ B := by
  intro i hi
  simp only [FrameTree.tags,widen,List.map_map,Finset.mem_union,List.mem_toFinset,
    List.mem_map] at hi
  rcases hi with ⟨u,_,rfl⟩|⟨u,_,rfl⟩ <;> exact u.1.property

def index {t k : ℕ} (x : (names A φ B).Frame) (hx : (names A φ B).allowed t k x) :
    Index A B t k :=
  ⟨widen A φ B x,allowed A φ B x hx,tags A φ B x⟩

end Focus
end Batch

end Mixed
end GI.LogSquared.Positions
end

