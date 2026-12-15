import UCVRP.Groups
noncomputable section
namespace UC
open Finset
set_option maxHeartbeats 1200000
variable {ι : Type*}
lemma excess (I : Finset ι) (x r : ι → ℝ) (z M : ℝ)
    (h : ∀ i ∈ I, adm (x i) (r i) z)
    (hz : 0 ≤ z) (zu : z ≤ b) (hm : 0 ≤ M)
    (load : ∑ i ∈ I, x i ≤ 1)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → N (x i)*r i+N (x j)*r j ≤ M+b) :
    ∑ i ∈ I, E (x i) (r i) ≤ z+M := by
  classical
  let B := I.filter fun i => b < x i
  let A := I.filter fun i => ¬ b < x i
  let J := A.filter fun i => a < x i
  let H := A.filter fun i => ¬ a < x i
  let f := fun i => E (x i) (r i)
  have hb (i) (hi : i ∈ B) : i ∈ I ∧ b < x i := mem_filter.mp hi
  have ha (i) (hi : i ∈ A) : i ∈ I ∧ x i ≤ b :=
    ⟨(mem_filter.mp hi).1, le_of_not_gt (mem_filter.mp hi).2⟩
  have hj (i) (hi : i ∈ J) : i ∈ A := (mem_filter.mp hi).1
  have hmj (i) (hi : i ∈ J) : a < x i ∧ x i ≤ b :=
    ⟨(mem_filter.mp hi).2,(ha i (hj i hi)).2⟩
  have had (i) (hi : i ∈ J) := h i (ha i (hj i hi)).1
  have hj0 := sum_nonneg (s:=J) (f:=x) fun i hi => (had i hi).1
  have sp1 (p : ι → ℝ) : B.sum p + A.sum p = I.sum p := sum_filter_add_sum_filter_not I _ p
  have sp2 (p : ι → ℝ) : J.sum p + H.sum p = A.sum p := sum_filter_add_sum_filter_not A _ p
  have hH : H.sum f ≤ 0 := by
    apply sum_nonpos
    intro i hi
    exact sm (h i (ha i (mem_filter.mp hi).1).1) (le_of_not_gt (mem_filter.mp hi).2)
  have hs : 0 ≤ H.sum x := by
    apply sum_nonneg
    intro i hi
    exact (h i (ha i (mem_filter.mp hi).1).1).1
  have ll : B.sum x + J.sum x ≤ 1 := by linarith [sp1 x,sp2 x]
  have bd := sum_le_sum (s:=B) (fun i hi => (hb i hi).2.le)
  rw [sum_const,nsmul_eq_mul] at bd
  have card : B.card ≤ 3 := by
    by_contra! q
    have e : (4:ℝ) ≤ B.card := by exact_mod_cast q
    linarith [mul_le_mul_of_nonneg_right e bp.le,bb.1]
  change I.sum f ≤ _
  by_cases be : B.card = 0
  · have az : A.sum f ≤ z*A.sum x := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => noBig (h i (ha i hi).1) (ha i hi).2 hz
    have em : B = ∅ := card_eq_zero.mp be
    have la : A.sum x ≤ 1 := by simpa only [← sp1 x,em,sum_empty,zero_add] using load
    rw [← sp1 f,em,sum_empty,zero_add]
    linarith [mul_le_of_le_one_right hz la]
  suffices mid : B.sum f + J.sum f ≤ z+M by linarith [sp1 f,sp2 f]
  by_cases b1 : B.card = 1
  · obtain ⟨i,ei⟩ := card_eq_one.mp b1
    have bi := hb i (by simp [ei])
    rw [ei,sum_singleton] at ll ⊢
    apply one J had hmj (h i bi.1) bi.2 hz hm ll
    intro j hji
    have aj := ha j (hj j hji)
    exact pair i bi.1 j aj.1 (by intro e; subst j; linarith [bi.2,aj.2])
  by_cases b2 : B.card = 2
  · obtain ⟨i,j,ne,ei⟩ := card_eq_two.mp b2
    have bi := hb i (by simp [ei])
    have bj := hb j (by simp [ei])
    rw [ei,sum_insert (by simpa using ne),sum_singleton] at ll ⊢
    exact twoLarge J had hmj (h i bi.1) bi.2 (h j bj.1) bj.2 hz zu ll (pair i bi.1 j bj.1 ne)
  obtain ⟨i,j,k,ij,ik,jk,ei⟩ := card_eq_three.mp (show B.card = 3 by omega)
  have bi := hb i (by simp [ei])
  have bj := hb j (by simp [ei])
  have bk := hb k (by simp [ei])
  rw [ei,sum_insert (by simp [ij,ik]),sum_insert (by simpa using jk),sum_singleton] at ll ⊢
  have em : J = ∅ := by
    by_contra e
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr e
    have d := single_le_sum (s:=J) (f:=x) (fun l hl => (had l hl).1) hy
    linarith [(hmj y hy).1,bi.2,bj.2,bk.2,aa.1,bb.1]
  rw [em,sum_empty]
  have v := threeLarge (h i bi.1) bi.2 (h j bj.1) bj.2 (h k bk.1) bk.2 hz zu (by linarith)
  linarith
