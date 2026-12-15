import UCVRP.Match
import UCVRP.Proposition
noncomputable section
namespace UC.Space
open List Set
variable {ι : Type*} {G : Space ι} {d : ι → ℝ} {u v : ℝ}
lemma ordered {i j : ι} {l : List ι} (hi : i ∈ l) (hj : j ∈ l) (ne : i ≠ j) :
    [i,j].Sublist l ∨ [j,i].Sublist l := by
  induction l with
  | nil => simp at hi
  | cons x l ih =>
    rcases mem_cons.mp hi with e|a
    · subst x
      exact Or.inl ((singleton_sublist.mpr ((mem_cons.mp hj).resolve_left (Ne.symm ne))).cons₂ i)
    rcases mem_cons.mp hj with e|b
    · subst x; exact Or.inr ((singleton_sublist.mpr a).cons₂ j)
    exact (ih a b).imp (fun a => a.cons x) (fun b => b.cons x)
lemma tnonneg (hd : demand d) (l : List ι) : 0 ≤ tot d l := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => rw [tcons]; exact add_nonneg (hd i).1 ih
lemma orderedBid {i j : ι} {l : List ι} (hd : demand d) (load : tot d l ≤ 1)
    (o : [i,j].Sublist l) (u : ℝ) :
    ∃ D, G.Matching d u l D ∧ G.charge d u i+G.charge d u j-G.cost l ≤ D := by
  obtain ⟨p,h⟩ := o.exists_perm_append
  have f : d i + d j ≤ 1 := by
    rw [tperm d h,tapp,tcons,tcons,tnil] at load
    linarith [tnonneg hd p]
  by_cases k : 0 < G.save d u i j
  · have w := ((Matching.edge (G:=G) (d:=d) (u:=u) i j f k).join (Matching.skip p)).order h.symm
    exact ⟨_,w,by unfold save cost; linarith [G.shortcut G.o o]⟩
  · exact ⟨0,.skip _,by unfold save cost at *; linarith [G.shortcut G.o o]⟩

def options (G : Space ι) (d : ι → ℝ) (u : ℝ) (l : List ι) : Set ℝ :=
  {D | D=0 ∨ ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ D=G.charge d u i + G.charge d u j - G.cost l}
def top (f : ι → ℝ) (l : List ι) (W : ℝ) :=
  (∃ i ∈ l, W=f i) ∧ ∀ i ∈ l, f i ≤ W
lemma hasTop (f : ι → ℝ) {l : List ι} (h : l ≠ []) : ∃ W, top f l W := by
  classical
  obtain ⟨i,k,e⟩ := Finset.exists_max_image l.toFinset f ((toFinset_nonempty_iff l).mpr h)
  exact ⟨f i,⟨i,mem_toFinset.mp k,rfl⟩,fun j hj => e j (mem_toFinset.mpr hj)⟩
def maxSaving (G : Space ι) (d : ι → ℝ) (u : ℝ) (l : List ι) (M : ℝ) :=
  M ∈ G.options d u l ∧ ∀ e ∈ G.options d u l, e ≤ M
lemma hasSaving [Finite ι] (G : Space ι) (d : ι → ℝ) (u : ℝ) (l : List ι) :
    ∃ D, G.maxSaving d u l D := by
  let f := fun p : ι × ι => G.charge d u p.1 + G.charge d u p.2 - G.cost l
  have fin : (G.options d u l).Finite := by
    apply ((finite_range f).insert 0).subset
    rintro x (h|⟨i,_,j,_,_,rfl⟩)
    · exact Or.inl h
    exact Or.inr ⟨(i,j),rfl⟩
  obtain ⟨y,k,e⟩ := best fin ⟨0,Or.inl rfl⟩ Neg.neg
  exact ⟨_,k, fun x h => neg_le_neg_iff.mp (e x h)⟩

/-- Totals of route cost, two marker rewards, and the one-pair lower
bound on savings. All are in the original (unnormalized) units. -/
inductive Ledger (G : Space ι) (d : ι → ℝ) (u v : ℝ) :
    List ι → ℝ → ℝ → ℝ → ℝ → Prop
| nil : Ledger G d u v [] 0 0 0 0
| route {p : List ι} {W T M : ℝ} : tot d p ≤ 1 →
    top G.h p W → top (G.reward d v) p T → G.maxSaving d u p M →
    Ledger G d u v p (G.cost p) W T M
| join {p q : List ι} {A B W X T Y M N : ℝ} :
    Ledger G d u v p A W T M → Ledger G d u v q B X Y N →
    Ledger G d u v (p++q) (A+B) (W+X) (T+Y) (M+N)
| order {p q : List ι} {A W T M : ℝ} :
    Ledger G d u v p A W T M → Perm p q → Ledger G d u v q A W T M

variable {p : List ι} {C W T M : ℝ}
lemma Sol.account [Finite ι] (u v : ℝ) (h : G.Sol d p C) :
    ∃ R w t m, G.Ledger d u v p R w t m ∧ R ≤ C := by
  induction h with
  | @route l hl =>
    by_cases x : l=[]
    · subst l; exact ⟨_,_,_,_,.nil,by simp⟩
    obtain ⟨_,a⟩ := hasTop G.h x
    obtain ⟨_,b⟩ := hasTop (G.reward d v) x
    obtain ⟨_,c⟩ := G.hasSaving d u l
    exact ⟨_,_,_,_,.route hl a b c,le_rfl⟩
  | pair _ _ ih ik =>
    obtain ⟨_,_,_,_,a,h⟩ := ih
    obtain ⟨_,_,_,_,b,k⟩ := ik
    exact ⟨_,_,_,_,a.join b,add_le_add h k⟩
  | weaken _ k l ih =>
    obtain ⟨_,_,_,_,a,e⟩ := ih
    exact ⟨_,_,_,_,a.order k,e.trans l⟩

lemma Ledger.bids (hd : demand d) (h : G.Ledger d u v p C W T M) :
    G.Basis G.h p p (2*C-W) ∧ G.Basis (G.reward d v) p p (2*C-T) ∧
    ∃ D, G.Matching d u p D ∧ M ≤ D := by
  induction h with
  | nil => simp only [mul_zero,sub_zero]; exact ⟨.empty,.empty,0,.skip _,le_rfl⟩
  | @route l w t m hl a b q =>
    obtain ⟨i,hi,rfl⟩ := a.1
    obtain ⟨j,hj,rfl⟩ := b.1
    refine ⟨G.bid G.h l i hi,G.bid _ l j hj,?_⟩
    rcases q.1 with e|⟨i,hi,j,hj,ne,e⟩
    · exact ⟨0,.skip _,e.le⟩
    rw [e]
    rcases ordered hi hj ne with z|z
    · exact orderedBid hd hl z u
    rw [add_comm]
    exact orderedBid hd hl z u
  | @join p q A B W X T Y M N _ _ i j =>
    obtain ⟨a,b,k,t,e⟩ := i
    obtain ⟨c,g,w,f,z⟩ := j
    rw [show 2*(A+B)-(W+X)=(2*A-W)+(2*B-X) by ring,
      show 2*(A+B)-(T+Y)=(2*A-T)+(2*B-Y) by ring]
    exact ⟨a.join c,b.join g,_,t.join f,add_le_add e z⟩
  | order _ p i =>
    obtain ⟨a,b,k,t,e⟩ := i
    exact ⟨a.order p p,b.order p p,_,t.order p,e⟩

def Run (G : Space ι) (d : ι → ℝ) (u v : ℝ) (p : List ι) (out : ℝ) :=
  ∃ A B D, G.Cheapest G.h p A ∧ G.Cheapest (G.reward d v) p B ∧ G.Best d u p D ∧
    out=min (A+tot (G.charge d u) p-D) (B+tot (G.charge d v) p)

theorem runExists [Finite ι] (G : Space ι) (d : ι → ℝ) (u v : ℝ) (p : List ι) :
    ∃ out, G.Run d u v p out := by
  obtain ⟨A,h⟩ := G.minimumBasis G.h p
  obtain ⟨B,k⟩ := G.minimumBasis (G.reward d v) p
  obtain ⟨D,t⟩ := G.maximumMatching d u p
  exact ⟨_,_,_,_,h,k,t,rfl⟩
variable {out : ℝ}
theorem Run.feasible (e : G.Run d u v p out) (hd : demand d) (hp : p.Nodup)
    (hu : 0 ≤ u) (u' : u ≤ 1/2) (hv : 0 ≤ v) (v' : v ≤ 1/2) :
    G.Sol d p out := by
  obtain ⟨A,B,D,h,k,t,rfl⟩ := e
  rw [min_def]
  split
  · exact solutionA hd hu u' hp h.1 t.1
  exact solutionB hd hv v' k.1

/-- Lemma 5, avoiding division by costs (also covers zero-cost routes). -/
theorem lemma5 (hd : demand d) (e : G.Run d u v p out) (h : G.Ledger d u v p C W T M)
    (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ 1) :
    out ≤ 2*C+α*(tot (G.charge d u) p-W-M)+(1-α)*(tot (G.charge d v) p-T) := by
  obtain ⟨A,B,D,l,k,t,rfl⟩ := e
  obtain ⟨i,j,Y,f,q⟩ := h.bids hd
  let x := A+tot (G.charge d u) p-D
  let y := B+tot (G.charge d v) p
  have a1 : min x y ≤ 2*C+tot (G.charge d u) p-W-M :=
    (min_le_left x y).trans (by unfold x; linarith [l.2 _ i,t.2 Y f])
  have b1 : min x y ≤ 2*C+tot (G.charge d v) p-T :=
    (min_le_right x y).trans (by unfold y; linarith [k.2 _ j])
  change min x y ≤ _
  linarith only [mul_le_mul_of_nonneg_left a1 ha,
    mul_le_mul_of_nonneg_left b1 (sub_nonneg.2 hb)]
end UC.Space
