import UCVRP.Routes
import UCVRP.Copies

noncomputable section
namespace UC.Space
open List
variable {ι : Type*} {G : Space ι} {d : ι → ℝ} {u v : ℝ} {p : List ι}
  {X Y : List (List ι)}

/-- The two feasible solutions together with the values of both forest
minima and the matching maximum that certify their cost bounds. -/
def Candidates (G : Space ι) (d : ι → ℝ) (u v : ℝ) (p : List ι)
    (X Y : List (List ι)) :=
  Valid d p X ∧ Valid d p Y ∧ ∃ A B D,
    (G.Cover G.h p A ∧ ∀ W, G.Cover G.h p W → A ≤ W) ∧
    (G.Cover (G.reward d v) p B ∧ ∀ W, G.Cover (G.reward d v) p W → B ≤ W) ∧
    G.Best d u p D ∧ tot G.cost X ≤ A+tot (G.charge d u) p-D ∧
    tot G.cost Y ≤ B+tot (G.charge d v) p

theorem candidates_exist [Finite ι] (G : Space ι) (hd : demand d) (hp : p.Nodup)
    (hu : 0 ≤ u) (u' : u ≤ 1/2) (hv : 0 ≤ v) (v' : v ≤ 1/2) :
    ∃ X Y, G.Candidates d u v p X Y := by
  obtain ⟨_,A,B,D,h,k,t,_⟩ := G.runExists d u v p
  obtain ⟨X,x,q⟩ := (solutionA hd hu u' hp h.1 t.1).sound
  obtain ⟨Y,y,r⟩ := (solutionB hd hv v' k.1).sound
  exact ⟨X,Y,x,y,A,B,D,⟨cover_iff.mpr h.1,fun _ w => h.2 _ w.select⟩,
    ⟨cover_iff.mpr k.1,fun _ w => k.2 _ w.select⟩,t,q,r⟩

noncomputable def cheaper (G : Space ι) (X Y : List (List ι)) :=
  if tot G.cost X ≤ tot G.cost Y then X else Y

theorem Candidates.output (z : G.Candidates d u v p X Y) :
    Valid d p (G.cheaper X Y) ∧
    ∃ K, G.Run d u v p K ∧ tot G.cost (G.cheaper X Y) ≤ K := by
  obtain ⟨x,y,A,B,D,⟨h,q⟩,⟨k,r⟩,t,s,e⟩ := z
  refine ⟨by unfold cheaper; split <;> assumption,_,⟨A,B,D,
    ⟨h.select,fun _ w => q _ (cover_iff.mpr w)⟩,
    ⟨k.select,fun _ w => r _ (cover_iff.mpr w)⟩,t,rfl⟩,?_⟩
  unfold cheaper
  split
  · rename_i g
    exact le_min s (g.trans e)
  · rename_i g
    exact le_min ((le_of_not_ge g).trans s) e

theorem lemma5_routes (hd : demand d) (z : G.Candidates d u v p X Y)
    {C W T M : ℝ} (h : G.Ledger d u v p C W T M)
    (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ 1) :
    tot G.cost (G.cheaper X Y) ≤
      2*C+α*(tot (G.charge d u) p-W-M)+(1-α)*(tot (G.charge d v) p-T) := by
  obtain ⟨_,run,e⟩ := z.output.2
  exact e.trans (lemma5 hd run h α ha hb)

/-- Nonvacuity and the guarantee for every pair of certified outputs.
The comparison family is universally quantified after both choices. -/
theorem approximation [Finite ι] (G : Space ι) (d : ι → ℝ) (p : List ι)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (hp : p.Nodup) :
    (∃ X Y, G.Candidates d a b p X Y) ∧
    ∀ X Y, G.Candidates d a b p X Y →
      Valid d p (G.cheaper X Y) ∧ ∀ Q, Valid d p Q →
        tot G.cost (G.cheaper X Y) ≤ ((51-Real.sqrt 1353)/6)*tot G.cost Q := by
  refine ⟨G.candidates_exist hd hp ap.le (ab.le.trans bh.le) bp.le bh.le,?_⟩
  intro X Y z
  obtain ⟨ok,K,run,e⟩ := z.output
  exact ⟨ok,fun _ q => e.trans ((runBound hd hp run).2 _ (complete q))⟩
end UC.Space
