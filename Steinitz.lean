import SparseStep

open Finset
open scoped RealInnerProductSpace
noncomputable section

/-!
Ordering finite zero-sum families in Euclidean balls. Indices, rather than
vectors, are removed, so zero vectors and repetitions are permitted.
-/
namespace Steinitz

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [DecidableEq ι]

variable {R : Finset ι} {v : ι → E} {x : ι → ℝ} {d : ℕ} {r t : ℝ}

/-- q is the sum of the as yet unretired vectors. -/
private def total (v : ι → E) (R : Finset ι) := ∑ i ∈ R, v i

private lemma retire (hx : Rep v (d+1) R x) {k : ι} (hk : k ∈ R) (hk1 : x k = 1) :
    Rep v d (R.erase k) x := by
  refine ⟨hx.1, ?_, ?_⟩
  · have hs := hx.2.1
    rw [← add_sum_erase _ _ hk, ← add_sum_erase R v hk, hk1, one_smul] at hs
    exact add_left_cancel hs
  · have h : (R.erase k).filter (fun i => x i ≠ 0) =
        (R.filter fun i => x i ≠ 0).erase k := by ext; simp [and_assoc]
    rw [h, card_erase_of_mem (mem_filter.mpr ⟨hk, by simp [hk1]⟩)]
    have := hx.2.2
    omega

omit [InnerProductSpace ℝ E] in
private lemma total_erase {k : ι} (hk : k ∈ R) :
    total v R = v k + total v (R.erase k) := (add_sum_erase R v hk).symm

omit [DecidableEq ι] in
private lemma reduce_sum (hx : Rep v d R x) :
    (∑ i ∈ R.filter (fun i => x i ≠ 0), x i • v i) = total v R := by
  refine Eq.trans (sum_subset (filter_subset _ _) ?_) hx.2.1
  intro i hi h
  have hz : x i = 0 := Classical.byContradiction fun h' => h (mem_filter.mpr ⟨hi,h'⟩)
  rw [hz, zero_smul]

/-- Paying for an index early costs at most 1-t, leaving at most d-1 other terms. -/
private lemma paid_bound (hv : ∀ i, ‖v i‖ ≤ 1) (hx : Rep v d R x)
    (ht : 0 < t) (hr : (d : ℝ) - t ≤ r) {m : ι} (hm : m ∈ R) (hm' : t ≤ x m) :
    ‖-total v R + v m‖ ≤ r := by
  let S := R.filter fun i => x i ≠ 0
  have hms : m ∈ S := mem_filter.mpr ⟨hm,(ht.trans_le hm').ne'⟩
  have hs : ((S.erase m).card : ℝ) + 1 ≤ (d : ℝ) := by
    exact_mod_cast (show (S.erase m).card + 1 ≤ d by
      have hc : S.card ≤ d := hx.2.2
      have hp := card_pos.mpr (show S.Nonempty from ⟨m,hms⟩)
      rw [card_erase_of_mem hms]
      omega)
  have hnorm (i : ι) : ‖x i • v i‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ x i from hx.1.1 i)]
    exact (mul_le_of_le_one_right (hx.1.1 i) (hv i)).trans (hx.1.2 i)
  have hb : ‖∑ i ∈ S.erase m, x i • v i‖ ≤ ((S.erase m).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using sum_le_sum (s := S.erase m) (fun i _ => hnorm i)
  have hc : ‖(1 - x m) • v m‖ ≤ 1 - x m := by
    have hnon : 0 ≤ 1 - x m := sub_nonneg.mpr (hx.1.2 m)
    rw [norm_smul, Real.norm_of_nonneg hnon]
    exact mul_le_of_le_one_right hnon (hv m)
  have he : -total v R + v m = (1 - x m) • v m - ∑ i ∈ S.erase m, x i • v i := by
    rw [← reduce_sum hx, ← add_sum_erase S _ hms, sub_smul, one_smul]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  linarith

omit [DecidableEq ι] in
/-- If the immediate choice k would leave the ball, some other index
    has both a large coefficient and a large projection. -/
private lemma find_early (hv : ∀ i, ‖v i‖ ≤ 1) (hx : Rep v d R x)
    (ht : 0 < t) (hdt : (d : ℝ) * t ≤ r) (hbig : r < ‖total v R‖) :
    ∃ i ∈ R, t ≤ x i ∧ t * ‖total v R‖ ≤ ⟪total v R, v i⟫ := by
  let q := total v R
  let S := R.filter fun i => x i ≠ 0
  have hp : 0 < ‖q‖ := lt_of_le_of_lt ((mul_nonneg (Nat.cast_nonneg _) ht.le).trans hdt) hbig
  by_contra hn
  have hterm (i : ι) (hi : i ∈ S) : ⟪q, x i • v i⟫ ≤ t * ‖q‖ := by
    rw [real_inner_smul_right]
    have h0 : 0 ≤ x i := hx.1.1 i
    by_cases h : x i < t
    · have hvi := (real_inner_le_norm q (v i)).trans
        (mul_le_of_le_one_right hp.le (hv i))
      exact (mul_le_mul_of_nonneg_left hvi h0).trans (mul_le_mul_of_nonneg_right h.le hp.le)
    · have h' : ⟪q, v i⟫ ≤ t * ‖q‖ := by
        by_contra! hgt
        exact hn ⟨i, (mem_filter.mp hi).1, le_of_not_gt h, hgt.le⟩
      exact (mul_le_mul_of_nonneg_left h' h0).trans
        (mul_le_of_le_one_left (mul_nonneg ht.le hp.le) (hx.1.2 i))
  have hq : (∑ i ∈ S, x i • v i) = q := reduce_sum hx
  have he : ‖q‖ ^ 2 = ∑ i ∈ S, ⟪q, x i • v i⟫ := by
    rw [← inner_sum, hq, real_inner_self_eq_norm_sq]
  have hcard : (S.card : ℝ) ≤ d := by exact_mod_cast (show S.card ≤ d from hx.2.2)
  have hh : ‖q‖ ^ 2 ≤ r * ‖q‖ := calc
    _ ≤ ∑ _i ∈ S, t * ‖q‖ := he.le.trans (sum_le_sum hterm)
    _ = ((S.card : ℝ) * t) * ‖q‖ := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hcard ht.le).trans hdt) hp.le
  rw [sq] at hh
  exact (not_le.mpr hbig) (le_of_mul_le_mul_right hh hp)

private lemma first_safe {p q w u : E} (h : -p = w + q)
    (hp : ‖p‖ ≤ r) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (huq : t * ‖q‖ ≤ ⟪q, u⟫) (hbig : r < ‖q‖) (ht : 0 < t) (htr : 3/2 ≤ t * r) :
    ‖p + u‖ ≤ r := by
  have hw' : ⟪-w, u⟫ ≤ 1 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_neg]
    exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans hw
  have he : ⟪p, u⟫ = ⟪-w, u⟫ - ⟪q, u⟫ := by
    have h' : p = -w - q := by rw [← neg_neg p,h]; abel
    rw [h', inner_sub_left]
  have hi : ⟪p, u⟫ ≤ -(1/2 : ℝ) := by linarith [mul_lt_mul_of_pos_left hbig ht]
  have hu' : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hle : ‖p + u‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [norm_add_sq_real]
    linarith
  exact le_trans (by nlinarith [norm_nonneg p] : ‖p + u‖ ≤ ‖p‖) hp

/-- A continuation starting at minus the sum of the unused vectors. -/
private def Good (v : ι → E) (r : ℝ) (R : Finset ι) : Prop :=
  ∃ L : List ι, L.Nodup ∧ L.toFinset = R ∧
    ∀ n : ℕ, ‖-total v R + ((L.take n).map v).sum‖ ≤ r

omit [InnerProductSpace ℝ E] in
private lemma shift {m : ι} (hm : m ∈ R) :
    -total v R + v m = -total v (R.erase m) := by
  rw [total_erase hm]
  abel

omit [InnerProductSpace ℝ E] in
private lemma prepend {k : ι} (hk : k ∈ R) (hp : ‖total v R‖ ≤ r)
    (h : Good v r (R.erase k)) : Good v r R := by
  obtain ⟨L, hn, he, hb⟩ := h
  have hnk : k ∉ L := by
    intro hm
    have hm' := List.mem_toFinset.mpr hm
    rw [he] at hm'
    exact (notMem_erase k R) hm'
  refine ⟨k :: L, List.nodup_cons.mpr ⟨hnk,hn⟩, ?_, ?_⟩
  · rw [List.toFinset_cons, he, insert_erase hk]
  · intro n
    cases n with
    | zero => simpa using hp
    | succ n =>
      rw [List.take_succ_cons, List.map_cons, List.sum_cons, ← add_assoc, shift hk]
      exact hb n

variable [FiniteDimensional ℝ E]

/-- At most one index m in R has already been used. In that case x m ≥ t.
    Induct on R, including any already used index in its size. -/
private lemma continuations (hv : ∀ i, ‖v i‖ ≤ 1) (hE : Module.finrank ℝ E ≤ d)
    (ht : 0 < t) (hr : (d : ℝ) - t ≤ r) (hdt : (d : ℝ) * t ≤ r) (htr : 3/2 ≤ t * r)
    (R : Finset ι) (x : ι → ℝ) (hx : Rep v d R x) :
    (‖total v R‖ ≤ r → Good v r R) ∧
    (∀ m ∈ R, t ≤ x m → Good v r (R.erase m)) := by
  induction R using Finset.strongInductionOn generalizing x with
  | _ R ih =>
    constructor
    · intro hp
      rcases R.eq_empty_or_nonempty with hnil | ⟨j,hj⟩
      · subst R
        refine ⟨[], by simp, by simp, fun n => ?_⟩
        simpa using hp
      obtain ⟨y, hy, _, k, hk, hyk⟩ := sparse_step hE hx hj
      have hs := retire hy hk hyk
      obtain ⟨ordinary, marked⟩ := ih _ (erase_ssubset hk) y hs
      by_cases h : ‖total v (R.erase k)‖ ≤ r
      · exact prepend hk hp (ordinary h)
      -- k alone would leave the ball. Use m first, then k.
      obtain ⟨m,hm,hym,hproj⟩ := find_early hv hs ht hdt (lt_of_not_ge h)
      obtain ⟨hmk,hmR⟩ := mem_erase.mp hm
      have he : -(-total v R) = v k + total v (R.erase k) := by
        rw [neg_neg, total_erase hk]
      have hfirst := first_safe he (by rwa [norm_neg]) (hv k) (hv m) hproj
        (lt_of_not_ge h) ht htr
      rw [shift hmR, norm_neg] at hfirst
      refine prepend hmR hp (prepend (mem_erase.mpr ⟨Ne.symm hmk, hk⟩) hfirst ?_)
      rw [erase_right_comm]
      exact marked m hm hym
    · intro m hm hm'
      obtain ⟨y,hy,hxy,k,hk,hyk⟩ := sparse_step hE hx hm
      obtain ⟨ordinary, marked⟩ := ih _ (erase_ssubset hk) y (retire hy hk hyk)
      have hp := paid_bound hv hx ht hr hm hm'
      rw [shift hm, norm_neg] at hp
      by_cases h : k = m
      · subst k
        exact ordinary hp
      · refine prepend (mem_erase.mpr ⟨h,hk⟩) hp ?_
        rw [erase_right_comm]
        exact marked m (mem_erase.mpr ⟨Ne.symm h,hm⟩) (hm'.trans hxy)

/-- Euclidean rearrangement bound in dimension at most d, for d at least three.
    Every index occurs exactly once, even when the family has repeated vectors. -/
theorem euclidean_steinitz [Fintype ι] (hd : 3 ≤ d) (hE : Module.finrank ℝ E ≤ d)
    (v : ι → E) (hv : ∀ i, ‖v i‖ ≤ 1) (hz : ∑ i, v i = 0) :
    ∃ L : List ι, L.Nodup ∧ L.toFinset = univ ∧
      ∀ n : ℕ, ‖((L.take n).map v).sum‖ ≤ (d : ℝ)^2 / (d + 1 : ℝ) := by
  let D := (d : ℝ)
  let t := D / (D+1)
  let r := D^2 / (D+1)
  have hD : 3 ≤ D := by unfold D; exact_mod_cast hd
  have hD0 : 0 < D := by linarith
  have hD1 : 0 < D+1 := by linarith
  have h34 : 3/4 ≤ t := by
    unfold t
    rw [le_div_iff₀ hD1]
    linarith
  have ht : 0 < t := by linarith
  have hdt : D * t = r := by unfold t r; ring
  have hr : D - t = r := by
    unfold t r
    field_simp
    ring
  have hr' : 9/4 ≤ r := by
    rw [← hdt]
    nlinarith
  have htr : 3/2 ≤ t * r := by nlinarith
  have hx : Rep v d univ 0 := by
    refine ⟨⟨le_rfl, fun _ => zero_le_one⟩, ?_, ?_⟩ <;> simp [hz]
  have htotal : total v univ = 0 := hz
  have hp : ‖total v univ‖ ≤ r := by rw [htotal,norm_zero]; linarith
  obtain ⟨L, hn, he, hb⟩ :=
    (continuations hv hE ht hr.le hdt.le htr _ _ hx).1 hp
  exact ⟨L, hn, he, fun n => by simpa only [htotal, neg_zero, zero_add] using hb n⟩

/-- In three dimensions every partial sum has Euclidean norm at most 9/4. -/
theorem steinitz_three {N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ i, ‖v i‖ ≤ 1) (hz : ∑ i, v i = 0) :
    ∃ L : List (Fin N), L.Nodup ∧ L.toFinset = univ ∧
      ∀ n : ℕ, ‖((L.take n).map v).sum‖ ≤ (9/4 : ℝ) := by
  have h := euclidean_steinitz (d := 3) le_rfl (E := EuclideanSpace ℝ (Fin 3))
    (by simp) v hv hz
  have hb : ((3 : ℕ) : ℝ)^2 / (((3 : ℕ) : ℝ) + 1) = 9/4 := by norm_num
  rwa [hb] at h

end Steinitz
