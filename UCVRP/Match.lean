import UCVRP.Minimum
noncomputable section
namespace UC.Space
open List Set
variable {ι : Type*} (G : Space ι) (d : ι → ℝ) (u : ℝ)
noncomputable def save (i j : ι) := G.charge d u i + G.charge d u j - G.cost [i,j]
/-- Disjoint positive-saving pairs on a list. Nodup of the ground list
is imposed when using the optimum. -/
inductive Matching : List ι → ℝ → Prop
| skip (p) : Matching p 0
| edge (i j) : d i+d j ≤ 1 → 0 < G.save d u i j → Matching [i,j] (G.save d u i j)
| join {p q : List ι} {A B : ℝ} : Matching p A → Matching q B → Matching (p++q) (A+B)
| order {p q : List ι} {A : ℝ} : Matching p A → Perm p q → Matching q A
def gains := insert (0:ℝ) (range fun p : ι × ι => G.save d u p.1 p.2)
def Best (p : List ι) (A : ℝ) :=
  G.Matching d u p A ∧ ∀ B, G.Matching d u p B → B ≤ A
variable {G d u} {p q : List ι} {A B : ℝ}
lemma Matching.tokens (m : G.Matching d u p A) : A ∈ sums (G.gains d u) p.length := by
  have z : (0:ℝ) ∈ sums (G.gains d u) 1 := digit (Or.inl rfl)
  induction m with
  | skip p =>
    induction p with
    | nil => exact rfl
    | cons i p ih => simpa using cat ih z
  | edge i j _ _ =>
    have s : G.save d u i j ∈ sums (G.gains d u) 1 := digit (Or.inr ⟨(i,j),rfl⟩)
    simpa using cat s z
  | join _ _ a b => rw [length_append]; exact cat a b
  | order _ e ih => rw [← e.length_eq]; exact ih
theorem maximumMatching [Finite ι] (G : Space ι) (d : ι → ℝ) (u : ℝ) (p : List ι) :
    ∃ A, G.Best d u p A := by
  have f : (G.gains d u).Finite := (finite_range _).insert _
  have fs : {w | G.Matching d u p w}.Finite :=
    (sumsFinite f p.length).subset fun _ w => Matching.tokens w
  obtain ⟨a,h,e⟩ := best fs ⟨0,Matching.skip p⟩ Neg.neg
  exact ⟨a,h,fun b hb => neg_le_neg_iff.mp (e b hb)⟩
lemma Matching.invoice (m : G.Matching d u p A) :
    ∃ l r K, Perm (l++r) p ∧ G.Sol d l K ∧ K+A=tot (G.charge d u) l := by
  induction m with
  | skip p => exact ⟨[],p,0,Perm.refl _,solNil,add_zero _⟩
  | edge i j ok _ =>
    refine ⟨[i,j],[],_,Perm.refl _,Sol.route (by simpa),?_⟩
    simp only [save,tcons,tnil]; ring
  | join _ _ a b =>
    obtain ⟨l,r,K,k,v,h⟩ := a
    obtain ⟨l',r',K',k',v',h'⟩ := b
    refine ⟨l++l',r++r',_,?_,v.pair v',by rw [tapp]; linarith⟩
    apply Perm.trans _ (k.append k')
    simp only [append_assoc]
    exact (perm_append_comm_assoc l' r r').append_left l
  | order _ h ih =>
    obtain ⟨l,r,K,k,v,f⟩ := ih
    exact ⟨l,r,K,k.trans h,v,f⟩

noncomputable def mask (d : ι → ℝ) (keep : ι → Bool) (i : ι) : ℝ := if keep i then d i else 0
lemma filterTotal (d : ι → ℝ) (k : ι → Bool) (l : List ι) :
    tot (mask d k) l = tot d (l.filter k) := by
  induction l with
  | nil => rfl
  | cons i l ih => by_cases h : k i = true <;> simp [tcons,ih,filter_cons,h,mask] at *
lemma Sol.prune {k : ι → Bool} (h : G.Sol (mask d k) p A) :
    G.Sol d (p.filter k) A := by
  induction h with
  | @route p h =>
    rw [filterTotal] at h
    exact (Sol.route h).mono (G.shortcut G.o filter_sublist)
  | pair _ _ h w => rw [filter_append]; exact h.pair w
  | weaken _ p e ih => exact ih.weaken (p.filter _) e
lemma rewardPos (G : Space ι) (hd : demand d) (hu : u ≤ 1/2) (hl : 0 ≤ u) (i : ι) :
    0 ≤ bonus u (d i)*G.h i := by
  exact mul_nonneg (div_nonneg (le_min (hd i).1 (le_min hl (sub_nonneg.2 (hd i).2)))
    (by linarith)) (mul_nonneg (by norm_num) (G.nn ..))
theorem solutionA (hd : demand d) (hl : 0 ≤ u) (hu : u ≤ 1/2) (hp : p.Nodup)
    (w : G.Basis G.h p p A) (m : G.Matching d u p B) :
    G.Sol d p (A+tot (G.charge d u) p-B) := by
  classical
  obtain ⟨l,r,K,h,v,f⟩ := m.invoice
  have dj := (nodup_append.mp (h.nodup_iff.mpr hp)).2.2
  let k := fun i => decide (i ∈ r)
  have kr : r.filter k = r := filter_eq_self.mpr fun i hi => by simp [k,hi]
  have kl : l.filter k = [] := filter_eq_nil_iff.mpr fun i hi => by simpa [k] using (show i ∉ r from dj hi)
  have hf := h.filter k
  rw [filter_append,kl,kr,nil_append] at hf
  have hd' : demand (mask d k) := by
    intro i
    unfold mask
    split
    · exact hd i
    · norm_num
  have pay (i) : G.h i-G.h i ≤ bonus u (mask d k i)*G.h i := by
    rw [sub_self]; exact G.rewardPos hd' hu hl i
  have q := ((w.serve hd' hl hu pay).prune).reorder hf.symm
  have ch : G.charge (mask d k) u = mask (G.charge d u) k := by
    funext i
    unfold charge mask
    split
    · rfl
    · simp [price, max_eq_right (show -u ≤ 0 by linarith), min_eq_right zero_le_one]
  apply (v.pair q).weaken h
  rw [ch,filterTotal,tperm _ hf.symm,← tperm _ h,tapp]
  linarith

noncomputable def reward (G : Space ι) (d : ι → ℝ) (u : ℝ) (i : ι) := (1+bonus u (d i))*G.h i
theorem solutionB (hd : demand d) (hl : 0 ≤ u) (hu : u ≤ 1/2)
    (w : G.Basis (G.reward d u) p p A) :
    G.Sol d p (A+tot (G.charge d u) p) :=
  w.serve hd hl hu (fun i => by unfold reward; linarith)
end UC.Space
