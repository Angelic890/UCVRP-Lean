import UCVRP.Output

noncomputable section
namespace UC
open Finset
variable {ι : Type*}

/-- Maximum with zero included. This handles an empty set of pairs. -/
noncomputable def peak (I : Finset ι) (f : ι → ℝ) : ℝ :=
  (insert 0 (I.image f)).max' (insert_nonempty _ _)
lemma peak_nonneg (I : Finset ι) (f : ι → ℝ) : 0 ≤ peak I f :=
  le_max' _ _ (mem_insert_self _ _)
lemma le_peak {I : Finset ι} (f : ι → ℝ) {i : ι} (h : i ∈ I) : f i ≤ peak I f :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem f h))
lemma peak_le {I : Finset ι} {f : ι → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ I, f i ≤ t) : peak I f ≤ t := by
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl|e
  · exact ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp e
  exact h i hi
open scoped Classical in
noncomputable def pairPeak (I : Finset ι) (f : ι → ℝ) (c : ℝ) : ℝ :=
  peak ((I ×ˢ I).filter fun x => x.1 ≠ x.2) (fun x => f x.1+f x.2-c)

lemma pair_le {I : Finset ι} (f : ι → ℝ) (c : ℝ) {i j : ι}
    (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j) : f i+f j-c ≤ pairPeak I f c := by
  classical
  unfold pairPeak
  apply le_peak (i:=(i,j)) (fun k => f k.1+f k.2-c)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,ij⟩

/-- The normalized inequality with all three maxima evaluated explicitly.
There are no hypotheses about marker rewards or pair savings. -/
theorem proposition6_max (I : Finset ι) (x r : ι → ℝ)
    (dem : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    (load : ∑ i ∈ I, x i ≤ 1)
    (rad : ∀ i ∈ I, 0 ≤ r i ∧ r i ≤ 1) :
    b*((∑ i ∈ I, price a (x i)*r i) - peak I r
      - pairPeak I (fun i => price a (x i)*r i) 1) +
    (1-b)*((∑ i ∈ I, price b (x i)*r i) -
      peak I (fun i => (1+bonus b (x i))*r i)) ≤ s := by
  refine Space.proposition6_form I x r _ _ _ dem load
    (fun i hi => ⟨(rad i hi).1, le_peak _ hi⟩) (peak_nonneg ..)
    (peak_le zero_le_one (fun i hi => (rad i hi).2)) ?_
    (fun i hi => le_peak (fun k => (1+bonus b (x k))*r k) hi) (peak_nonneg ..)
    (fun i hi j hj e => pair_le (fun l => price a (x l)*r l) 1 hi hj e)
  apply peak_le (peak_nonneg ..)
  intro i hi
  have k : 0 ≤ bonus b (x i) :=
    div_nonneg (le_min (dem i hi).1 (le_min bp.le (sub_nonneg.2 (dem i hi).2)))
      (by linarith [bh])
  exact (le_mul_of_one_le_left (rad i hi).1 (by linarith : 1 ≤ 1+bonus b (x i))).trans
    (le_peak (fun j => (1+bonus b (x j))*r j) hi)

namespace Space
open List
open scoped Classical
variable {G : Space ι} {L d : ι → ℝ} {p : List ι} {u v : ℝ}
noncomputable def high (f : ι → ℝ) (l : List ι) := peak l.toFinset f
lemma top_high {f : ι → ℝ} (nn : ∀ i, 0 ≤ f i) (h : p ≠ []) :
    top f p (high f p) := by
  obtain ⟨W,⟨i,hi,rfl⟩,t⟩ := hasTop f h
  have x : high f p = f i := le_antisymm
    (peak_le (nn i) (fun j hj => t j (mem_toFinset.mp hj)))
    (le_peak _ (mem_toFinset.mpr hi))
  rw [x]
  exact ⟨⟨i,hi,rfl⟩,t⟩
lemma high_nil (f : ι → ℝ) : high f [] = 0 :=
  le_antisymm (peak_le le_rfl (by simp)) (peak_nonneg ..)
lemma ref_max (G : Space ι) (nn : ∀ i, 0 ≤ L i) (Q : List (List ι)) :
    G.Ref L Q.flatten (tot (fun l => 2*G.cost l-high L l) Q) := by
  induction Q with
  | nil => exact .nil
  | cons l q ih =>
    rw [tcons,flatten_cons]
    by_cases e : l=[]
    · subst l; simpa [high_nil] using ih
    obtain ⟨i,hi,h⟩ := (top_high nn e).1
    rw [h]
    exact (Ref.tour l i hi).join ih

/-- Lemma 3 with an arbitrary list of reference tours. Empty lists cost zero. -/
theorem lemma3_max [Finite ι] (G : Space ι) (L : ι → ℝ) (I : List ι)
    (h : ∀ i, G.h i ≤ L i) :
    ∃ W C, G.Cover L I W ∧ (∀ D, G.Cover L I D → W ≤ D) ∧
      G.Marked L I C ∧ C ≤ W ∧ ∀ Q : List (List ι), Q.flatten.Perm I →
        W ≤ tot (fun l => 2*G.cost l-high L l) Q := by
  obtain ⟨w,c,e,f,k,r,t⟩ := G.lemma3_cover L I
  have nn (i : ι) : 0 ≤ L i := (mul_nonneg (by norm_num) (G.nn ..)).trans (h i)
  exact ⟨w,c,e,f,k,r,fun Q i => t _ ((G.ref_max nn Q).order i)⟩

noncomputable def saving (G : Space ι) (d : ι → ℝ) (u : ℝ) (l : List ι) :=
  pairPeak l.toFinset (G.charge d u) (G.cost l)

lemma actualSaving (G : Space ι) (d : ι → ℝ) (u : ℝ) (p : List ι) :
    G.maxSaving d u p (G.saving d u p) := by
  refine ⟨?_,?_⟩
  · unfold saving pairPeak peak
    have k := max'_mem (insert 0
      (((p.toFinset ×ˢ p.toFinset).filter fun x => x.1 ≠ x.2).image
        (fun x => G.charge d u x.1+G.charge d u x.2-G.cost p))) (insert_nonempty _ _)
    rcases mem_insert.mp k with e|f
    · exact Or.inl e
    obtain ⟨⟨i,j⟩,h,w⟩ := mem_image.mp f
    obtain ⟨q,e⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_product.mp q
    exact Or.inr ⟨i,mem_toFinset.mp a,j,mem_toFinset.mp b,e,w.symm⟩
  · rintro y (e|⟨i,hi,j,hj,ne,rfl⟩)
    · rw [e]; exact peak_nonneg ..
    exact pair_le (G.charge d u) (G.cost p) (mem_toFinset.mpr hi) (mem_toFinset.mpr hj) ne

lemma exactLedger (G : Space ι) (hd : demand d) (u : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1/2)
    {Q : List (List ι)} (hQ : Valid d p Q) :
    G.Ledger d u v p (tot G.cost Q) (tot (high G.h) Q)
      (tot (high (G.reward d v)) Q) (tot (G.saving d u) Q) := by
  have nn (i : ι) : 0 ≤ G.h i := mul_nonneg (by norm_num) (G.nn ..)
  have rn (i : ι) : 0 ≤ G.reward d v i := by
    unfold reward
    linarith [nn i,G.rewardPos hd hv' hv i]
  obtain ⟨order,loads⟩ := hQ
  apply Ledger.order _ order
  clear order
  induction Q with
  | nil => exact .nil
  | cons l q ih =>
    rw [tcons,tcons,tcons,tcons,flatten_cons]
    apply Ledger.join _ (ih (fun r h => loads r (by simp [h])))
    by_cases e : l=[]
    · subst l
      have z : G.saving d u [] = 0 := by
        unfold saving pairPeak
        apply le_antisymm _ (peak_nonneg ..)
        apply peak_le le_rfl
        simp
      rw [z,high_nil,high_nil,empty]
      exact .nil
    exact .route (loads _ (by simp)) (top_high nn e) (top_high rn e) (G.actualSaving d u l)

/-- Lemma 5 on an arbitrary feasible reference family. All three
deductions are explicit sums of route maxima in cost units. -/
theorem lemma5_max {X Y Q : List (List ι)} (hd : demand d) (hv : 0 ≤ v) (hv' : v ≤ 1/2)
    (z : G.Candidates d u v p X Y) (hQ : Valid d p Q)
    (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ 1) :
    tot G.cost (G.cheaper X Y) ≤ 2*tot G.cost Q +
      α*(tot (G.charge d u) p-tot (high G.h) Q-tot (G.saving d u) Q) +
      (1-α)*(tot (G.charge d v) p-tot (high (G.reward d v)) Q) :=
  lemma5_routes hd z (G.exactLedger hd u hv hv' hQ) α ha hb

/-- Start from an ordered tour and any member as its marker. -/
theorem lemma2_routes (G : Space ι) (hd : demand d) (hu : 0 ≤ u) (hu' : u ≤ 1/2)
    {i : ι} (hi : i ∈ p) :
    ∃ R, Valid d p R ∧ tot G.cost R ≤
      G.cost p + tot (G.charge d u) p - bonus u (d i)*G.h i := by
  obtain ⟨l,r,rfl⟩ := mem_iff_append.mp hi
  have k : Perm (i::(l.reverse++r)) (l++i::r) :=
    (((reverse_perm l).append_right r).cons i).trans perm_middle.symm
  have q := G.double i l.reverse r
  rw [reverse_reverse] at q
  rw [q,← tperm _ k]
  exact ((G.lemma2 hd hu hu' i l.reverse r).reorder k).sound

end Space
end UC
