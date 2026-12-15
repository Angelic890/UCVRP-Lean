import UCVRP.Main

noncomputable section
namespace UC.Space
open List
variable {ι : Type*} {G : Space ι} {d : ι → ℝ} {p : List ι} {C : ℝ}
/-- Ordinary routes, each encoded by its ordered customer list.
The two depot connections are implicit in cost. -/
def Valid (d : ι → ℝ) (p : List ι) (R : List (List ι)) :=
  R.flatten.Perm p ∧ ∀ l ∈ R, tot d l ≤ 1
lemma Sol.sound (h : G.Sol d p C) :
    ∃ R, Valid d p R ∧ tot G.cost R ≤ C := by
  induction h with
  | @route l k => exact ⟨[l],by simpa [Valid],by simp⟩
  | pair _ _ i j =>
    obtain ⟨r,⟨hr,w⟩,a⟩ := i
    obtain ⟨s,⟨hs,z⟩,b⟩ := j
    refine ⟨r++s,⟨by rw [flatten_append]; exact hr.append hs,?_⟩,by rw [tapp]; exact add_le_add a b⟩
    intro l hl
    exact (mem_append.mp hl).elim (w l) (z l)
  | weaken _ k l ih =>
    obtain ⟨r,⟨hr,w⟩,a⟩ := ih
    exact ⟨r,⟨hr.trans k,w⟩,a.trans l⟩
lemma complete {R : List (List ι)} (h : Valid d p R) :
    G.Sol d p (tot G.cost R) := by
  apply Sol.reorder _ h.1
  have ok := h.2
  clear h
  induction R with
  | nil => exact solNil
  | cons l r ih =>
    rw [tcons,flatten_cons]
    exact (Sol.route (ok _ (by simp))).pair (ih (fun i hi => ok i (by simp [hi])))

theorem proposition6_form (I : Finset ι) (x r : ι → ℝ) (w t m : ℝ)
    (dem : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1)
    (load : ∑ i ∈ I, x i ≤ 1)
    (rad : ∀ i ∈ I, 0 ≤ r i ∧ r i ≤ w)
    (hw : 0 ≤ w) (wc : w ≤ 1)
    (gt : w ≤ t) (marker : ∀ i ∈ I, (1+bonus b (x i))*r i ≤ t)
    (hm : 0 ≤ m)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → price a (x i)*r i+price a (x j)*r j-1 ≤ m) :
    b*((∑ i ∈ I, price a (x i)*r i)-w-m) +
      (1-b)*((∑ i ∈ I, price b (x i)*r i)-t) ≤ s := by
  have k (i) (hi : i ∈ I) : mark (x i)*r i ≤ g*t := by
    rw [markEq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (marker i hi) gp.le
  have l (i) (hi : i ∈ I) (j) (hj : j ∈ I) (ne : i ≠ j) :
      N (x i)*r i+N (x j)*r j ≤ b*m+b*1 := by
    unfold N
    linarith [mul_le_mul_of_nonneg_left (pair i hi j hj ne) bp.le]
  have q := proposition6 I x r 1 w (g*t) (b*m) dem load rad hw wc
    (mul_le_mul_of_nonneg_left gt gp.le) k (mul_nonneg bp.le hm) l
  have e : (∑ i ∈ I, P (x i)*r i) =
     b*(∑ i ∈ I,price a (x i)*r i)+g*(∑ i ∈ I,price b (x i)*r i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold P N; ring
  rw [e] at q
  unfold g at q
  linarith

/-- Concrete list-valued form of the approximation guarantee. -/
theorem routeGuarantee [Finite ι] (G : Space ι) (d : ι → ℝ) (p : List ι)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (hp : p.Nodup) :
    ∃ B R, G.Run d a b p B ∧ Valid d p R ∧ tot G.cost R ≤ B ∧
      ∀ Q, Valid d p Q → B ≤ ((51-Real.sqrt 1353)/6)*tot G.cost Q := by
  obtain ⟨out,e,k,h⟩ := G.theorem1 d p hd hp
  obtain ⟨r,t,m⟩ := k.sound
  exact ⟨out,r,e,t,m,fun q hq => h _ (complete hq)⟩
end UC.Space
