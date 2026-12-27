import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

open Finset
open scoped RealInnerProductSpace
noncomputable section

/-!
A sparse step in a box with prescribed vector sum.
The distinguished coordinate may be chosen before taking the step.
-/
namespace Steinitz

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {R : Finset ι} {v : ι → E} {x : ι → ℝ} {d : ℕ}

/-- A feasible representation supported by at most d indices of R. -/
def Rep (v : ι → E) (d : ℕ) (R : Finset ι) (x : ι → ℝ) : Prop :=
  x ∈ Set.Icc (0 : ι → ℝ) 1 ∧
  (∑ i ∈ R, x i • v i) = ∑ i ∈ R, v i ∧
  (R.filter fun i => x i ≠ 0).card ≤ d

/-- Move in a feasible direction until a lower or upper constraint is met. -/
private lemma hitBox {S : Finset ι} {u : ι → ℝ}
    (hx : ∀ i ∈ S, x i ∈ Set.Ioo (0 : ℝ) 1 ∨ (x i = 0 ∧ 0 ≤ u i))
    (hu : ∃ i ∈ S, u i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i ∈ S, x i + t * u i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ i ∈ S, x i + t * u i = 1 ∨ (x i ≠ 0 ∧ x i + t * u i = 0) := by
  let f (i : ι) := if 0 < u i then (1 - x i) / u i else x i / (-u i)
  have hn : (S.filter fun i => u i ≠ 0).Nonempty := by
    obtain ⟨i, hi, h⟩ := hu
    exact ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
  obtain ⟨j, hj, hmin⟩ := exists_min_image _ f hn
  obtain ⟨hjS, hju⟩ := mem_filter.mp hj
  have ht : 0 < f j := by
    unfold f
    split_ifs with h
    · apply div_pos _ h
      rcases hx j hjS with ⟨_, h'⟩ | ⟨h', _⟩ <;> linarith
    · have hneg := lt_of_le_of_ne (le_of_not_gt h) hju
      apply div_pos _ (neg_pos.mpr hneg)
      rcases hx j hjS with ⟨h', _⟩ | ⟨_, h'⟩
      · exact h'
      · linarith
  refine ⟨f j, ht, ?_, j, hjS, ?_⟩
  · intro i hi
    have hxi : 0 ≤ x i ∧ x i ≤ 1 := by
      rcases hx i hi with ⟨ha, hb⟩ | ⟨ha, _⟩ <;> constructor <;> linarith
    rcases lt_trichotomy (u i) 0 with h | h | h
    · have hb := hmin i (mem_filter.mpr ⟨hi, h.ne⟩)
      simp only [f, ite_eq_right (not_lt.mpr h.le)] at hb
      have hh : f j * (-u i) ≤ x i := (le_div_iff₀ (neg_pos.mpr h)).mp hb
      constructor <;> nlinarith [hxi.2]
    · simpa [h, Set.mem_Icc] using hxi
    · have hb := hmin i (mem_filter.mpr ⟨hi, h.ne'⟩)
      have hfi : f i = (1 - x i) / u i := ite_eq_left h
      rw [hfi] at hb
      have hh := (le_div_iff₀ h).mp hb
      constructor <;> nlinarith [hxi.1]
  · unfold f
    split_ifs with h
    · left
      rw [div_mul_cancel₀ _ h.ne']
      ring
    · have hn' := lt_of_le_of_ne (le_of_not_gt h) hju
      right
      constructor
      · rcases hx j hjS with ⟨h', _⟩ | ⟨_, h'⟩
        · exact h'.ne'
        · linarith
      · have h' := div_mul_cancel₀ (x j) (neg_ne_zero.mpr hju)
        linarith

/-- Here there is only a lower constraint. -/
private lemma hitZero {S : Finset ι} {u : ι → ℝ}
    (hx : ∀ i ∈ S, 0 < x i) (hu : ∃ i ∈ S, 0 < u i) :
    ∃ t : ℝ, (∀ i ∈ S, 0 ≤ x i - t * u i) ∧ ∃ i ∈ S, x i - t * u i = 0 := by
  obtain ⟨k,hk,h⟩ := hu
  obtain ⟨j, hj, hm⟩ := exists_min_image (S.filter fun i => 0 < u i)
    (fun i => x i / u i) ⟨k, mem_filter.mpr ⟨hk, h⟩⟩
  obtain ⟨hjs, hjp⟩ := mem_filter.mp hj
  refine ⟨x j / u j, ?_, j, hjs, by rw [div_mul_cancel₀ _ hjp.ne', sub_self]⟩
  intro i hi
  by_cases h' : 0 < u i
  · exact sub_nonneg.mpr ((le_div_iff₀ h').mp (hm i (mem_filter.mpr ⟨hi,h'⟩)))
  · exact sub_nonneg.mpr (le_trans
      (mul_nonpos_of_nonneg_of_nonpos (div_pos (hx j hjs) hjp).le (le_of_not_gt h')) (hx i hi).le)

variable [DecidableEq ι]

private lemma compact_rep (v : ι → E) (d : ℕ) (R : Finset ι) :
    IsCompact {x : ι → ℝ | Rep v d R x} := by
  classical
  let F := R.powerset.filter fun S => S.card ≤ d
  let Z := fun (S : Finset ι) => ⋂ i ∈ R \ S, {x : ι → ℝ | x i = 0}
  have hc : IsClosed (⋃ S ∈ F, Z S) := by
    apply isClosed_biUnion_finset
    intro S _
    exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const
  have hZ : {x : ι → ℝ | (R.filter fun i => x i ≠ 0).card ≤ d} = ⋃ S ∈ F, Z S := by
    ext x
    simp only [F, Z, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, mem_filter,
      mem_powerset, mem_sdiff]
    constructor
    · intro h
      refine ⟨R.filter fun i => x i ≠ 0, ⟨filter_subset _ _, h⟩, ?_⟩
      intro i hi
      exact Classical.byContradiction fun hn => hi.2 (mem_filter.mpr ⟨hi.1, hn⟩)
    · rintro ⟨S, ⟨_, hS⟩, hz⟩
      refine le_trans (card_le_card ?_) hS
      intro i hi
      obtain ⟨hr, hn⟩ := mem_filter.mp hi
      exact Classical.byContradiction fun h => hn (hz i ⟨hr, h⟩)
  rw [← hZ] at hc
  have hV : Continuous (fun x : ι → ℝ => ∑ i ∈ R, x i • v i) := by
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  exact isCompact_Icc.inter_right ((isClosed_eq hV continuous_const).inter hc)

/-- A maximizing representation with fewest nonzero coefficients. -/
private lemma best_rep (hx : Rep v d R x) (j : ι) :
    ∃ y, Rep v d R y ∧ x j ≤ y j ∧
      ∀ z, Rep v d R z → y j ≤ z j →
        y j = z j ∧ (R.filter fun i => y i ≠ 0).card ≤ (R.filter fun i => z i ≠ 0).card := by
  obtain ⟨w, hw, hm⟩ :=
    (compact_rep v d R).exists_isMaxOn ⟨x, hx⟩ (continuous_apply j).continuousOn
  classical
  let P (n : ℕ) := ∃ z, Rep v d R z ∧ w j ≤ z j ∧ (R.filter fun i => z i ≠ 0).card = n
  have hP : ∃ n, P n := ⟨_, w, hw, le_rfl, rfl⟩
  obtain ⟨y, hy, hwy, hcy⟩ := Nat.find_spec hP
  refine ⟨y, hy, le_trans (hm hx) hwy, ?_⟩
  intro z hz h
  exact ⟨le_antisymm h (le_trans (hm hz) hwy), hcy.le.trans
    (Nat.find_min' hP (show P _ from ⟨z, hz, hwy.trans h, rfl⟩))⟩

/-- At a support-minimal maximizer, a short improving direction must reach one.
    The same argument works for a horizontal direction inside the old support. -/
private lemma advance {j : ι} {T : Finset ι} (hx : Rep v d R x)
    (opt : ∀ z, Rep v d R z → x j ≤ z j →
        x j = z j ∧ (R.filter fun i => x i ≠ 0).card ≤ (R.filter fun i => z i ≠ 0).card)
    (no : ¬ ∃ y, Rep v (d+1) R y ∧ x j ≤ y j ∧ ∃ k ∈ R, y k = 1)
    (hTR : T ⊆ R) (hST : (R.filter fun i => x i ≠ 0) ⊆ T)
    (hT : T.card ≤ d+1)
    (u : ι → ℝ) (hu : ∃ i ∈ R, u i ≠ 0)
    (hzero : ∀ i, i ∉ T → u i = 0)
    (hdir : ∀ i ∈ R, x i = 0 → 0 ≤ u i)
    (hsum : (∑ i ∈ R, u i • v i) = 0)
    (hobj : 0 < u j ∨ (u j = 0 ∧ T = (R.filter fun i => x i ≠ 0))) : False := by
  have hlo : ∀ i ∈ R, x i ∈ Set.Ioo (0 : ℝ) 1 ∨ (x i = 0 ∧ 0 ≤ u i) := by
    intro i hi
    by_cases h : x i = 0
    · exact Or.inr ⟨h, hdir i hi h⟩
    refine Or.inl ⟨lt_of_le_of_ne (hx.1.1 i) (Ne.symm h), lt_of_le_of_ne (hx.1.2 i) ?_⟩
    intro hi1
    exact no ⟨x, ⟨hx.1, hx.2.1, hx.2.2.trans (Nat.le_succ _)⟩, le_rfl, i, hi, hi1⟩
  obtain ⟨t, ht, hbox, k, hk, hhit⟩ := hitBox hlo hu
  let y := fun i => x i + t * u i
  have hy : y ∈ Set.Icc (0 : ι → ℝ) 1 := by
    have hp : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      by_cases hi : i ∈ R
      · exact hbox i hi
      · have h := hzero i (fun h => hi (hTR h))
        simpa [y, h, Set.mem_Icc] using (show 0 ≤ x i ∧ x i ≤ 1 from ⟨hx.1.1 i, hx.1.2 i⟩)
    exact ⟨fun i => (hp i).1, fun i => (hp i).2⟩
  have hys : (∑ i ∈ R, y i • v i) = ∑ i ∈ R, v i := by
    simp only [y, add_smul, mul_smul, sum_add_distrib, ← Finset.smul_sum, hx.2.1, hsum,
      smul_zero, add_zero]
  have hsub : (R.filter fun i => y i ≠ 0) ⊆ T := by
    intro i hi
    obtain ⟨hir, hiy⟩ := mem_filter.mp hi
    by_contra h
    have hz : x i = 0 := by
      by_contra hh
      exact h (hST (mem_filter.mpr ⟨hir,hh⟩))
    exact hiy (by simp [y,hz,hzero i h])
  have hxy : x j ≤ y j := le_add_of_nonneg_right
    (mul_nonneg ht.le (hobj.elim (fun h => h.le) (fun h => h.1.ge)))
  rcases hhit with h | ⟨hn,h⟩
  · exact no ⟨y, ⟨hy,hys,(card_le_card hsub).trans hT⟩, hxy, k,hk,h⟩
  have hlt : (R.filter fun i => y i ≠ 0).card < T.card := by
    apply card_lt_card
    refine ⟨hsub, fun h' => ?_⟩
    exact (mem_filter.mp (h' (hST (mem_filter.mpr ⟨hk,hn⟩)))).2 h
  obtain ⟨heq,hc⟩ := opt y ⟨hy,hys,by omega⟩ hxy
  rcases hobj with h | ⟨_,h⟩
  · exact (ne_of_lt (lt_add_of_pos_right (x j) (mul_pos ht h))) heq
  · rw [h] at hlt
    exact (not_lt.mpr hc) hlt

private lemma relation [FiniteDimensional ℝ E] (v : ι → E) (hE : Module.finrank ℝ E ≤ d)
    {T : Finset ι} (hT : d + 1 < T.card) (hTR : T ⊆ R) (j : ι) :
    ∃ e : ι → ℝ, (∃ i ∈ T, e i ≠ 0) ∧ (∀ i, i ∉ T → e i = 0) ∧
      e j = 0 ∧ (∑ i ∈ R, e i • v i) = 0 := by
  classical
  let A := T.erase j
  have hc : d < A.card := by
    unfold A
    by_cases h : j ∈ T
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  have hn : ¬ LinearIndependent ℝ (fun i : A => v i) := by
    intro h
    have h' := h.fintype_card_le_finrank
    rw [Fintype.card_coe] at h'
    omega
  rw [Fintype.not_linearIndependent_iff] at hn
  obtain ⟨g,hg,i,hi⟩ := hn
  let e := fun k => if hk : k ∈ A then g ⟨k,hk⟩ else (0 : ℝ)
  have he : ∀ k, k ∉ A → e k = 0 := fun k hk => dite_eq_right hk
  refine ⟨e, ⟨i, (mem_erase.mp i.property).2, ?_⟩,
    fun k hk => he k (fun h => hk (mem_erase.mp h).2), he j (by simp [A]), ?_⟩
  · simpa [e,i.property] using hi
  · have hAR : A ⊆ R := (erase_subset _ _).trans hTR
    rw [← sum_subset hAR (fun k _ hk => by rw [he k hk, zero_smul])]
    rw [sum_subtype A (p := fun i => i ∈ A) (fun i => Iff.rfl)]
    refine Eq.trans (sum_congr rfl ?_) hg
    intro k _
    rw [show e k = g k from dite_eq_left k.property]

omit [DecidableEq ι] in
private lemma orient {P : Finset ι} {e : ι → ℝ} {j : ι}
    (hn : ∃ i ∈ P, e i ≠ 0) (hj : e j = 0) (hs : (∑ i ∈ R, e i • v i) = 0) :
    ∃ w : ι → ℝ, (∃ i ∈ P, 0 < w i) ∧ (∀ i, e i = 0 → w i = 0) ∧
      w j = 0 ∧ (∑ i ∈ R, w i • v i) = 0 := by
  obtain ⟨i, hi, h⟩ := hn
  rcases h.lt_or_gt with h | h
  · refine ⟨fun k => -e k, ⟨i, hi, neg_pos.mpr h⟩, fun k hk => neg_eq_zero.mpr hk,
      neg_eq_zero.mpr hj, ?_⟩
    simp only [neg_smul, sum_neg_distrib, hs, neg_zero]
  · exact ⟨e, ⟨i, hi, h⟩, fun _ h => h, hj, hs⟩

/-- Movement towards the all-ones vector can be localized to at most d+1
    indices, unless an old dependence already gives a usable direction. -/
theorem sparse_step [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E ≤ d) (hx : Rep v d R x) {j : ι} (hj : j ∈ R) :
    ∃ y, Rep v (d+1) R y ∧ x j ≤ y j ∧ ∃ k ∈ R, y k = 1 := by
  classical
  obtain ⟨a, ha, hxa, opt⟩ := best_rep hx j
  suffices ∃ y, Rep v (d+1) R y ∧ a j ≤ y j ∧ ∃ k ∈ R, y k = 1 by
    obtain ⟨y,hy,h,hk⟩ := this
    exact ⟨y,hy,hxa.trans h,hk⟩
  by_contra no
  have haj : a j < 1 := by
    refine lt_of_le_of_ne (ha.1.2 j) (fun h => ?_)
    exact no ⟨a, ⟨ha.1, ha.2.1, ha.2.2.trans (Nat.le_succ _)⟩, le_rfl, j, hj, h⟩
  let S := R.filter fun i => a i ≠ 0
  have hSR : S ⊆ R := filter_subset _ _
  let P (n : ℕ) := ∃ T : Finset ι, T.card = n ∧ S ⊆ T ∧ T ⊆ R ∧
    ∃ u : ι → ℝ, 0 < u j ∧ (∀ i, i ∉ T → u i = 0) ∧
      (∀ i ∈ T \ S, 0 < u i) ∧ (∑ i ∈ R, u i • v i) = 0
  have hp : ∃ n, P n := by
    refine ⟨R.card, R, rfl, hSR, Subset.rfl, fun i => if i ∈ R then 1 - a i else 0,
      by simpa [hj] using sub_pos.mpr haj, fun i hi => ite_eq_right hi, ?_, ?_⟩
    · intro i hi
      obtain ⟨hir,hns⟩ := mem_sdiff.mp hi
      have hz : a i = 0 := by
        by_contra h
        exact hns (mem_filter.mpr ⟨hir,h⟩)
      simp [hir,hz]
    · calc
        _ = ∑ i ∈ R, (v i - a i • v i) := by
          apply sum_congr rfl
          intro i hi
          simp [hi,sub_smul]
        _ = 0 := by rw [sum_sub_distrib,ha.2.1,sub_self]
  obtain ⟨T, hcard, hST, hTR, u, huj, hu0, hu, hus⟩ := Nat.find_spec hp
  by_cases ht : T.card ≤ d+1
  · refine advance ha opt no hTR hST ht u ⟨j,hj,huj.ne'⟩ hu0 ?_ hus (Or.inl huj)
    intro i _ hi
    by_cases h : i ∈ T
    · exact (hu i (mem_sdiff.mpr ⟨h, fun hiS => (mem_filter.mp hiS).2 hi⟩)).le
    · exact (hu0 i h).ge
  obtain ⟨e,hen,he0,hej,hes⟩ := relation v hE (lt_of_not_ge ht) hTR j
  by_cases he : ∃ i ∈ T \ S, e i ≠ 0
  · obtain ⟨w,hw,hw0,hwj,hws⟩ := orient he hej hes
    obtain ⟨t, ht0, k, hk, htk⟩ := hitZero hu hw
    let z := fun i => u i - t * w i
    have hz0 : ∀ i, i ∉ T → z i = 0 := by
      intro i hi
      simp [z, hu0 i hi, hw0 i (he0 i hi)]
    let B := T.filter fun i => i ∈ S ∨ z i ≠ 0
    have hb : B.card < T.card := by
      apply card_lt_card
      refine ⟨filter_subset _ _, fun hf => ?_⟩
      obtain ⟨hkt,hks⟩ := mem_sdiff.mp hk
      exact (mem_filter.mp (hf hkt)).2.elim hks (fun h => h htk)
    have hpb : P B.card := by
      refine ⟨B, rfl, fun i hi => mem_filter.mpr ⟨hST hi, Or.inl hi⟩,
        (filter_subset _ _).trans hTR, z, by simpa [z, hwj] using huj, ?_, ?_, ?_⟩
      · intro i hi
        by_contra h
        have hiT : i ∈ T := Classical.byContradiction fun hn => h (hz0 i hn)
        exact hi (mem_filter.mpr ⟨hiT, Or.inr h⟩)
      · intro i hi
        obtain ⟨hib,his⟩ := mem_sdiff.mp hi
        obtain ⟨hit,hzi⟩ := mem_filter.mp hib
        exact lt_of_le_of_ne (ht0 i (mem_sdiff.mpr ⟨hit,his⟩)) (hzi.resolve_left his).symm
      · simp only [z, sub_smul, mul_smul, sum_sub_distrib, ← Finset.smul_sum,
          hus, hws, smul_zero, sub_zero]
    rw [hcard] at hb
    exact (not_lt.mpr (Nat.find_min' hp hpb)) hb
  · obtain ⟨w, ⟨k,hk,hkw⟩, hw0, hwj, hws⟩ := orient hen hej hes
    have hzero : ∀ i, i ∉ S → w i = 0 := by
      intro i hi
      apply hw0
      by_cases hit : i ∈ T
      · by_contra h
        exact he ⟨i, mem_sdiff.mpr ⟨hit,hi⟩,h⟩
      · exact he0 i hit
    apply advance ha opt no hSR (Subset.refl S) (ha.2.2.trans (Nat.le_succ _)) w
      ⟨k, hTR hk, hkw.ne'⟩ hzero _ hws (Or.inr ⟨hwj,rfl⟩)
    intro i _ hi
    exact (hzero i (fun h => (mem_filter.mp h).2 hi)).ge

end Steinitz
