module

public import GIReduce.Bound.LogSquared.Series.Terminal

@[expose] public section

/-!
# Separate accounts for local operations and recursive packets
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Series
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {S} (h : Labels.Margin S F c w u N) (fee : ℕ) (f : Inputs F c w u)

inductive Meter where
  | work
  | calls

namespace Meter

variable (m : Meter) {α β I : Type} {a b : ℕ}

def read (e q : ℕ) := match m with
  | work => e
  | calls => q

def cost (p : Dialogue F c w u α) := m.read (p.localCost f) (p.requests f).length

theorem bound {p : Dialogue F c w u α} (he : p.localCost f ≤ a)
    (hq : (p.requests f).length ≤ b) : m.cost f p ≤ m.read a b := by
  cases m
  · exact he
  · exact hq

theorem done (x : α) : m.cost f (.done x) = 0 := by cases m <;> rfl

theorem bind (p : Dialogue F c w u α) (q : α → Dialogue F c w u β) :
    m.cost f (p.bind q) = m.cost f p + m.cost f (q (p.run f)) := by
  cases m
  · exact Query.localCost_bind _ _ _
  simp only [cost,read,Query.requests_bind,List.length_append]

theorem charge (p : Dialogue F c w u α) :
    m.cost f (.charge fee p) = m.read fee 0 + m.cost f p := by
  cases m
  · rfl
  exact (Nat.zero_add _).symm

theorem fill [DecidableEq I] (x : α) (call : I → Dialogue F c w u α)
    (l : List I) (hb : ∀ i, m.cost f (call i) ≤ a) :
    m.cost f (Collect.fill x call l) ≤ l.length * a := by
  cases m
  · simp only [cost,read,Collect.localCost]
    exact Query.map_sum_le _ _ _ (fun i _ => hb i)
  simp only [cost,read,Collect.requests]
  exact Query.flatMap_length_le _ _ _ (fun i _ => hb i)

end Meter


end GI.LogSquared.Wide.Series
end
