import Target

private def tableQ : List (ℕ × ℕ × ℚ × ℚ) :=
  [(17,4,1,4),(17,4,2,4),(17,4,1/2,4),(17,4,2/3,133/39),(17,4,3/5,39/10),
   (29,6,7,6),(29,6,14,17/3),(29,6,1/4,23/4),(29,6,157/11,731/132),
   (33,8,15/4,15/2),(33,8,23/4,8)]

private def coveredQ (a b p s : ℕ) (lo hi : ℚ) : Bool :=
  let period := (p : ℚ) / 2
  decide (⌈((b : ℚ) * lo - (a : ℚ) * (period - (s : ℚ))) / period⌉ ≤
    ⌊((b : ℚ) * hi - (a : ℚ) * s) / period⌋)

private theorem coveredQ_correct (a b p s : ℕ) (lo hi : ℚ) :
    coveredQ a b p s lo hi = true ↔ ramseyRationalCovered a b p s lo hi := by
  unfold coveredQ ramseyRationalCovered
  simp only [decide_eq_true_eq]
  rw [← Rat.ceil_cast (α := ℝ) (((b : ℚ) * lo -
    (a : ℚ) * ((p : ℚ) / 2 - (s : ℚ))) / ((p : ℚ) / 2)),
    ← Rat.floor_cast (α := ℝ) (((b : ℚ) * hi -
    (a : ℚ) * (s : ℚ)) / ((p : ℚ) / 2))]
  push_cast
  rfl

private theorem tableQ_real :
    tableQ.map (fun (p,s,u,gap) => (p,s,(u : ℝ),(gap : ℝ))) =
      ramseyTwentyTwoGapData := by
  norm_num [tableQ, ramseyTwentyTwoGapData]

private def checkedQ : Finset (ℕ × ℕ) :=
  ramseyTwentyTwoRemainingPairs.filter (fun q =>
    coveredQ q.1 q.2 33 8 (9/25) (16/25) = true)

private def tableCoversQ (a b : ℕ) (row : ℕ × ℕ × ℚ × ℚ) : Bool :=
  let (p,s,u,gap) := row
  let delta := ((s : ℚ) - gap) / 110
  coveredQ a b p s (u - delta) (u + delta)

private theorem allRemainingCoveredQ :
    ((List.range 6).all fun a => (List.range 58).all fun b =>
      !decide ((a,b) ∈ ramseyTwentyTwoRemainingPairs \ checkedQ) ||
        tableQ.any (tableCoversQ a b)) = true := by
  decide +kernel

theorem ramseyTwentyTwoPairs_checked : by
    classical
    let checked := ramseyTwentyTwoRemainingPairs.filter
      (fun q => ramseyRationalCovered q.1 q.2 33 8 (9/25) (16/25))
    exact ramseyTwentyTwoRemainingPairs.card = 187 ∧ checked.card = 104 ∧
      (∀ q ∈ ramseyTwentyTwoRemainingPairs \ checked,
        ∃ (p s : ℕ) (u gap : ℝ), (p,s,u,gap) ∈ ramseyTwentyTwoGapData ∧
          let δ := ((s : ℝ) - gap) / 110
          ramseyRationalCovered q.1 q.2 p s (u - δ) (u + δ)) := by
  classical
  change ramseyTwentyTwoRemainingPairs.card = 187 ∧
    (ramseyTwentyTwoRemainingPairs.filter
      (fun q => ramseyRationalCovered q.1 q.2 33 8 (9/25) (16/25))).card = 104 ∧ _
  have filter_eq : ramseyTwentyTwoRemainingPairs.filter
      (fun q => ramseyRationalCovered q.1 q.2 33 8 (9/25) (16/25)) = checkedQ := by
    unfold checkedQ
    refine Finset.filter_congr (fun q _ => ?_)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (coveredQ_correct q.1 q.2 33 8 (9/25) (16/25)).symm
  constructor
  · decide +kernel
  constructor
  · rw [filter_eq]
    decide +kernel
  · intro q hq
    rw [filter_eq] at hq
    have bounds := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1)
    have ha : q.1 ∈ List.range 6 := List.mem_range.mpr (by
      have h := (Finset.mem_Icc.mp bounds.1).2
      omega)
    have hb : q.2 ∈ List.range 58 := List.mem_range.mpr (by
      have h := (Finset.mem_Icc.mp bounds.2).2
      omega)
    have result := List.all_eq_true.mp (List.all_eq_true.mp allRemainingCoveredQ q.1 ha) q.2 hb
    simp [hq] at result
    obtain ⟨p,s,u,gap,hrow,hcheck⟩ := result
    refine ⟨p,s,u,gap,?_,?_⟩
    · rw [← tableQ_real]
      exact List.mem_map.mpr ⟨(p,s,u,gap), hrow, rfl⟩
    · have h := (coveredQ_correct q.1 q.2 p s
        (u - ((s : ℚ) - gap) / 110) (u + ((s : ℚ) - gap) / 110)).mp hcheck
      push_cast at h
      exact h

private theorem ramseyResidue_add_period {p : ℝ} (hp : p ≠ 0) (x : ℝ) (z : ℤ) :
    ramseyResidue p (x + z*p) = ramseyResidue p x := by
  have hdiv : (x + (z : ℝ)*p)/p = x/p + z := by
    field_simp [hp]
  unfold ramseyResidue
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

private def ramseyAdjacentGaps (xs : List ℝ) : List ℝ :=
  (xs.zip xs.tail).map fun pq => pq.2 - pq.1

private theorem ramseyMaxFold_le_iff (xs : List ℝ) (a b : ℝ) :
    xs.foldl max a ≤ b ↔ a ≤ b ∧ ∀ z ∈ xs, z ≤ b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.forall_mem_cons]
    tauto

private theorem ramseyAdjacentGaps_cons (a b : ℝ) (xs : List ℝ) :
    ramseyAdjacentGaps (a :: b :: xs) = (b - a) :: ramseyAdjacentGaps (b :: xs) := rfl

private theorem ramseyList_cover (a : ℝ) (xs : List ℝ) (G : ℝ)
    (hG : ∀ z ∈ ramseyAdjacentGaps (a :: xs), z ≤ G)
    (x : ℝ) (hax : a ≤ x) (hxl : x < (a :: xs).getLastD 0) :
    ∃ y ∈ a :: xs, x < y ∧ y ≤ x + G := by
  induction xs generalizing a with
  | nil => simp at hxl; linarith
  | cons b xs ih =>
    rw [ramseyAdjacentGaps_cons, List.forall_mem_cons] at hG
    by_cases hxb : x < b
    · exact ⟨b, by simp, hxb, by linarith [hG.1]⟩
    · have hxl' : x < (b :: xs).getLastD 0 := by simpa using hxl
      obtain ⟨y, hy, hxy, hyG⟩ := ih b hG.2 (le_of_not_gt hxb) hxl'
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy, hyG⟩

private theorem ramseyResidue_bounds {p : ℝ} (hp : 0 < p) (x : ℝ) :
    0 ≤ ramseyResidue p x ∧ ramseyResidue p x < p := by
  unfold ramseyResidue
  exact ⟨Int.sub_floor_div_mul_nonneg x hp, Int.sub_floor_div_mul_lt x hp⟩

private def ramseyListGap (p : ℝ) (xs : List ℝ) : ℝ :=
  (ramseyAdjacentGaps xs ++ [p + xs.headD 0 - xs.getLastD 0]).foldl max 0

private theorem ramseyListGap_le_iff (p : ℝ) (xs : List ℝ) (G : ℝ) :
    ramseyListGap p xs ≤ G ↔
      0 ≤ G ∧ (∀ z ∈ ramseyAdjacentGaps xs, z ≤ G) ∧
        p + xs.headD 0 - xs.getLastD 0 ≤ G := by
  simp [ramseyListGap, ramseyMaxFold_le_iff, and_assoc]

private theorem ramseyPeriodic_cover {p : ℝ} (hp : 0 < p) (a : ℝ) (xs : List ℝ)
    (x : ℝ) :
    ∃ y ∈ a :: xs, ∃ n : ℤ, x < y + n*p ∧ y + n*p ≤ x + ramseyListGap p (a :: xs) := by
  let G := ramseyListGap p (a :: xs)
  have hG := (ramseyListGap_le_iff p (a :: xs) G).mp le_rfl
  let n : ℤ := ⌊(x-a)/p⌋
  let r : ℝ := x - n*p
  have hr : a ≤ r ∧ r < a+p := by
    have e : ramseyResidue p (x-a) = r-a := by unfold ramseyResidue r n; ring
    have h := ramseyResidue_bounds hp (x-a)
    rw [e] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  by_cases hrl : r < (a :: xs).getLastD 0
  · obtain ⟨y, hy, hry, hyG⟩ := ramseyList_cover a xs G hG.2.1 r hr.1 hrl
    exact ⟨y, hy, n, by dsimp [r] at hry; linarith, by dsimp [r] at hyG; linarith⟩
  · have hwrap := hG.2.2
    simp only [List.headD_cons] at hwrap
    refine ⟨a, by simp, n+1, ?_, ?_⟩ <;> push_cast
    · dsimp [r] at hr
      linarith [hr.2]
    · have hh := le_of_not_gt hrl
      dsimp [r] at hh
      linarith

private theorem ramseySortedAdjacent_empty {xs : List ℝ} (hs : xs.Pairwise (· ≤ ·))
    {a b : ℝ} (hab : (a,b) ∈ xs.zip xs.tail) :
    a ∈ xs ∧ b ∈ xs ∧ ∀ y ∈ xs, ¬ (a < y ∧ y < b) := by
  obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp hab
  have hi' : i + 1 < xs.length := by
    simp only [List.length_zip, Nat.lt_min, List.length_tail] at hi
    omega
  have hzip : (xs[i], xs[i+1]) = (a,b) := by
    simpa only [List.getElem_zip, List.getElem_tail] using h
  obtain ⟨ha, hb⟩ := Prod.mk.inj hzip
  subst a
  subst b
  refine ⟨List.getElem_mem _, List.getElem_mem _, ?_⟩
  intro y hy hy'
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  have hmon : ∀ (s t : ℕ) (hs' : s < xs.length) (ht' : t < xs.length), s ≤ t →
      xs[s] ≤ xs[t] := by
    intro s t hsp htp hst
    rcases eq_or_lt_of_le hst with rfl | hst
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hs s t hsp htp hst
  by_cases hj' : j ≤ i
  · exact (not_lt_of_ge (hmon j i hj (by omega) hj')) hy'.1
  · exact (not_lt_of_ge (hmon (i+1) j hi' hj (by omega))) hy'.2

private theorem ramseyListGap_le_of_cover {p G : ℝ} (hp : 0 < p) (hG : 0 ≤ G)
    (a : ℝ) (xs : List ℝ) (hs : (a :: xs).Pairwise (· ≤ ·))
    (hbounds : ∀ y ∈ a :: xs, 0 ≤ y ∧ y < p)
    (hcover : ∀ x : ℝ, ∃ y ∈ a :: xs, ∃ n : ℤ, x < y+n*p ∧ y+n*p ≤ x+G) :
    ramseyListGap p (a :: xs) ≤ G := by
  apply (ramseyListGap_le_iff _ _ _).mpr
  refine ⟨hG, ?_, ?_⟩
  · intro g hg
    obtain ⟨⟨l,r⟩, hlr, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hl, hr, hempty⟩ := ramseySortedAdjacent_empty hs hlr
    obtain ⟨y, hy, n, hly, hyG⟩ := hcover l
    suffices r ≤ y + n*p by dsimp; linarith
    by_contra! hyr
    have hn : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hn | hn
      · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        have hh := mul_le_mul_of_nonneg_right hn' hp.le
        linarith [(hbounds y hy).2, (hbounds l hl).1]
      · have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hh := mul_le_mul_of_nonneg_right hn' hp.le
        linarith [(hbounds y hy).1, (hbounds r hr).2]
    subst n
    simp at hly hyr
    exact hempty y hy ⟨hly, hyr⟩
  · let last := (a :: xs).getLastD 0
    obtain ⟨y, hy, n, hly, hyG⟩ := hcover last
    have hyLast : y ≤ last := by
      dsimp only [last]
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
      exact hs.rel_getLast hy
    have hn : 1 ≤ n := by
      by_contra! hn
      have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
      have hh := mul_nonpos_of_nonpos_of_nonneg hn' hp.le
      linarith
    have hay : a ≤ y := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact (List.pairwise_cons.mp hs).1 y hy
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hh := mul_le_mul_of_nonneg_right hn' hp.le
    change p + a - last ≤ G
    linarith

private noncomputable def ramseyPoints (p : ℝ) (M : ℕ) (f : ℕ → ℝ) : Finset ℝ :=
  (Finset.range M).image fun k => ramseyResidue p (f k)

private theorem ramseyPoints_coverage {p : ℝ} (hp : 0 < p) {M : ℕ} (hM : 0 < M)
    (f : ℕ → ℝ) (x : ℝ) :
    ∃ k < M, ∃ n : ℤ, x < f k+n*p ∧ f k+n*p ≤
      x + ramseyListGap p ((ramseyPoints p M f).sort (· ≤ ·)) := by
  let xs := (ramseyPoints p M f).sort (· ≤ ·)
  have hmem : ramseyResidue p (f 0) ∈ xs := by
    simp only [xs, Finset.mem_sort, ramseyPoints, Finset.mem_image, Finset.mem_range]
    exact ⟨0, hM, rfl⟩
  cases hxs : xs with
  | nil => simp [hxs] at hmem
  | cons a tail =>
      obtain ⟨y, hy, n, hxy, hyG⟩ := ramseyPeriodic_cover hp a tail x
      have hy' : y ∈ xs := by simpa only [hxs] using hy
      simp only [xs, Finset.mem_sort, ramseyPoints, Finset.mem_image, Finset.mem_range] at hy'
      obtain ⟨k, hk, rfl⟩ := hy'
      refine ⟨k, hk, n-⌊f k / p⌋, ?_, ?_⟩
      · unfold ramseyResidue at hxy
        push_cast
        linarith
      · unfold ramseyResidue at hyG
        change f k + (↑(n - ⌊f k / p⌋) : ℝ) * p ≤ x + ramseyListGap p xs
        rw [hxs]
        push_cast
        linarith

private theorem ramseyPoints_bound_of_coverage {p G : ℝ} (hp : 0 < p) (hG : 0 ≤ G)
    {M : ℕ} (hM : 0 < M) (f : ℕ → ℝ)
    (hcover : ∀ x : ℝ, ∃ k < M, ∃ n : ℤ, x < f k+n*p ∧ f k+n*p ≤ x+G) :
    ramseyListGap p ((ramseyPoints p M f).sort (· ≤ ·)) ≤ G := by
  let xs := (ramseyPoints p M f).sort (· ≤ ·)
  have hmem (y : ℝ) : y ∈ xs ↔ ∃ k < M, ramseyResidue p (f k) = y := by
    simp only [xs, Finset.mem_sort, ramseyPoints, Finset.mem_image, Finset.mem_range]
  have hs : xs.Pairwise (· ≤ ·) :=
    (ramseyPoints p M f).pairwise_sort (· ≤ ·)
  change ramseyListGap p xs ≤ G
  cases hxs : xs with
  | nil =>
    have h := (hmem _).mpr ⟨0, hM, rfl⟩
    simp [hxs] at h
  | cons a tail =>
    apply ramseyListGap_le_of_cover hp hG a tail (hxs ▸ hs)
    · intro y hy
      have hy' : y ∈ xs := hxs.symm ▸ hy
      obtain ⟨k, _, rfl⟩ := (hmem _).mp hy'
      exact ramseyResidue_bounds hp _
    · intro x
      obtain ⟨k, hk, n, hxy, hyG⟩ := hcover x
      have hr := (hmem _).mpr ⟨k, hk, rfl⟩
      refine ⟨ramseyResidue p (f k), hxs ▸ hr, n + ⌊f k / p⌋, ?_, ?_⟩
      · unfold ramseyResidue
        push_cast
        linarith
      · unfold ramseyResidue
        push_cast
        linarith

private theorem ramseyCircleGap_eq_points (p : ℝ) (M : ℕ) (u β : ℝ) :
    ramseyCircleGap p M u β =
      ramseyListGap p ((ramseyPoints p M (fun k => -u*(k : ℝ)^2-β*k)).sort (· ≤ ·)) := by
  classical
  simp only [ramseyCircleGap, ramseyListGap, ramseyAdjacentGaps, ramseyPoints, Finset.bind_def,
    Finset.pure_def, Finset.sup_singleton_apply, Finset.image_image, Function.comp_def]

private theorem ramseyCircleGap_le {p : ℝ} (hp : 0 < p) {M : ℕ} (hM : 0 < M) (u β : ℝ) :
    ramseyCircleGap p M u β ≤ p := by
  rw [ramseyCircleGap_eq_points]
  apply ramseyPoints_bound_of_coverage hp hp.le hM
  intro x
  let n : ℤ := ⌊x / p⌋
  have h := ramseyResidue_bounds hp x
  change 0 ≤ x - (n : ℝ) * p ∧ x - (n : ℝ) * p < p at h
  refine ⟨0, hM, n+1, ?_, ?_⟩ <;> push_cast <;> simp <;> linarith [h.1, h.2]

private def ramseyLiftCover (p q cap : ℝ) (count : ℕ) : Prop :=
  ∀ β x : ℝ, ∃ k : Fin count, ∃ z : ℤ,
    x < -q * (k.val : ℝ)^2 - β*k.val + (z : ℝ)*p ∧
    -q * (k.val : ℝ)^2 - β*k.val + (z : ℝ)*p ≤ x + cap


private def ramseyLiftValue {count : ℕ} (p q β : ℝ) (a : Fin count × ℤ) : ℝ :=
  -q * (a.1.val : ℝ)^2 - β * a.1.val + (a.2 : ℝ) * p

private theorem ramseyLift_pathHit {count : ℕ} (f : Fin count × ℤ → ℝ) (cap x : ℝ)
    (start : Fin count × ℤ) (path : List (Fin count × ℤ))
    (hPath : (start :: path).IsChain (fun a b => f b - f a ≤ cap))
    (hStart : f start ≤ x) (hLast : x < f ((start :: path).getLast (by simp))) :
    ∃ a ∈ start :: path, x < f a ∧ f a ≤ x+cap := by
  induction path generalizing start with
  | nil => simp at hLast; linarith
  | cons next rest ih =>
    rw [List.isChain_cons_cons] at hPath
    by_cases hNext : x < f next
    · exact ⟨next, by simp, hNext, by linarith [hPath.1]⟩
    · have hLast' : x < f ((next :: rest).getLast (by simp)) := by simpa using hLast
      obtain ⟨a, ha, ha₁, ha₂⟩ := ih next hPath.2 (le_of_not_gt hNext) hLast'
      exact ⟨a, List.mem_cons_of_mem _ ha, ha₁, ha₂⟩

private theorem ramseyLift_gap_between {count : ℕ} {p q β l u cap : ℝ}
    (hlo : l ≤ β) (hhi : β ≤ u) (a b : Fin count × ℤ)
    (hL : ramseyLiftValue p q l b - ramseyLiftValue p q l a ≤ cap)
    (hU : ramseyLiftValue p q u b - ramseyLiftValue p q u a ≤ cap) :
    ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ cap := by
  let s : ℝ := (a.1.val : ℝ) - b.1.val
  have h_affine (z : ℝ) :
      ramseyLiftValue p q β b - ramseyLiftValue p q β a =
      ramseyLiftValue p q z b - ramseyLiftValue p q z a + (β-z)*s := by
    unfold ramseyLiftValue s
    ring
  rcases le_or_gt 0 s with hs | hs
  · rw [h_affine u]
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hhi) hs
    linarith
  · rw [h_affine l]
    have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) hs.le
    linarith

private theorem ramseyLift_between {count : ℕ} {p q β l u cap : ℝ}
    (hlo : l ≤ β) (hhi : β ≤ u) (path : List (Fin count × ℤ))
    (hL : path.IsChain (fun a b => ramseyLiftValue p q l b - ramseyLiftValue p q l a ≤ cap))
    (hU : path.IsChain (fun a b => ramseyLiftValue p q u b - ramseyLiftValue p q u a ≤ cap)) :
    path.IsChain (fun a b => ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ cap) := by
  induction path with
  | nil => simp
  | cons a path ih =>
    cases path with
    | nil => simp
    | cons b rest =>
      rw [List.isChain_cons_cons] at hL hU ⊢
      exact ⟨ramseyLift_gap_between hlo hhi a b hL.1 hU.1, ih hL.2 hU.2⟩


private structure RamseyCell (count : ℕ) where
  upper : ℚ
  interior : List (Fin count × ℤ)

private def ramseyCellPath {count : ℕ} (zero : Fin count) (c : RamseyCell count) :
    List (Fin count × ℤ) := (zero,0) :: (c.interior ++ [(zero,1)])

private def ramseyRatLift {count : ℕ} (p q β : ℚ) (a : Fin count × ℤ) : ℚ :=
  -q * (a.1.val : ℚ)^2 - β * a.1.val + (a.2 : ℚ) * p

private def ramseyEdgeCheck {count : ℕ} (p q cap β : ℚ) :
    List (Fin count × ℤ) → Bool
  | a :: b :: xs =>
    decide (ramseyRatLift p q β b - ramseyRatLift p q β a ≤ cap) &&
      ramseyEdgeCheck p q cap β (b :: xs)
  | _ => true

private theorem ramseyEdgeCheck_sound {count : ℕ} {p q cap β : ℚ}
    {path : List (Fin count × ℤ)} (h : ramseyEdgeCheck p q cap β path = true) :
    path.IsChain (fun a b => ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ (cap : ℝ)) := by
  induction path with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [List.isChain_cons_cons]
      simp only [ramseyEdgeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      have hgap := h.1
      have hcast : ((ramseyRatLift p q β b - ramseyRatLift p q β a : ℚ) : ℝ) ≤
          (cap : ℝ) := by exact_mod_cast hgap
      refine ⟨?_, ih h.2⟩
      simpa only [ramseyRatLift, ramseyLiftValue, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul,
        Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_add] using hcast

private def ramseyCellCheck {count : ℕ} (p q cap upper : ℚ) (zero : Fin count) :
    ℚ → List (RamseyCell count) → Bool
  | lower, [] => decide (lower = upper)
  | lower, c :: cs =>
    ramseyEdgeCheck p q cap lower (ramseyCellPath zero c) &&
      ramseyEdgeCheck p q cap c.upper (ramseyCellPath zero c) &&
      ramseyCellCheck p q cap upper zero c.upper cs

private theorem ramseyCellCheck_append {count : ℕ} {p q cap lower middle upper : ℚ}
    {zero : Fin count} {left right : List (RamseyCell count)}
    (hL : ramseyCellCheck p q cap middle zero lower left = true)
    (hR : ramseyCellCheck p q cap upper zero middle right = true) :
    ramseyCellCheck p q cap upper zero lower (left ++ right) = true := by
  induction left generalizing lower with
  | nil =>
    have h : lower = middle := by simpa [ramseyCellCheck] using hL
    subst lower
    exact hR
  | cons c cs ih =>
    simp only [List.cons_append, ramseyCellCheck, Bool.and_eq_true] at hL ⊢
    exact ⟨hL.1, ih hL.2⟩

private theorem ramseyCellAt {count : ℕ} {p q cap lower : ℚ} (zero : Fin count)
    {cs : List (RamseyCell count)} (hc : ramseyCellCheck p q cap p zero lower cs = true)
    {β : ℝ} (hblo : (lower : ℝ) ≤ β) (hbhi : β < (p : ℝ)) :
    ∃ c : RamseyCell count,
      (ramseyCellPath zero c).IsChain
        (fun a b => ramseyLiftValue p q β b - ramseyLiftValue p q β a ≤ (cap : ℝ)) := by
  induction cs generalizing lower with
  | nil =>
    have he : lower = p := by simpa [ramseyCellCheck] using hc
    subst lower
    exact (not_lt_of_ge hblo hbhi).elim
  | cons c cs ih =>
    simp only [ramseyCellCheck, Bool.and_eq_true] at hc
    by_cases h : β ≤ (c.upper : ℝ)
    · refine ⟨c, ramseyLift_between hblo h _ ?_ ?_⟩
      · exact ramseyEdgeCheck_sound hc.1.1
      · exact ramseyEdgeCheck_sound hc.1.2
    · exact ih hc.2 (le_of_not_ge h)

private theorem ramseyLiftCover_of_cells {count : ℕ} {p q cap : ℚ} (hp : (0:ℚ) < p)
    (zero : Fin count) (hz : zero.val = 0) {cs : List (RamseyCell count)}
    (hcert : ramseyCellCheck p q cap p zero 0 cs = true) :
    ramseyLiftCover p q cap count := by
  intro β x
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let v : ℤ := ⌊β / (p : ℝ)⌋
  let b : ℝ := β - (v : ℝ)*p
  let w : ℤ := ⌊x / (p : ℝ)⌋
  let r : ℝ := x - (w : ℝ)*p
  have hb₀ : (0 : ℝ) ≤ b := Int.sub_floor_div_mul_nonneg _ hpR
  have hbp : b < p := Int.sub_floor_div_mul_lt _ hpR
  have hr₀ : (0 : ℝ) ≤ r := Int.sub_floor_div_mul_nonneg _ hpR
  have hrp : r < p := Int.sub_floor_div_mul_lt _ hpR
  obtain ⟨cell,hcell⟩ := ramseyCellAt zero hcert (by simpa using hb₀) hbp
  have hlo : ramseyLiftValue p q b (zero, 0) ≤ r := by
    simpa [ramseyLiftValue, hz] using hr₀
  have hhi : r < ramseyLiftValue p q b
      (((zero,0) :: (cell.interior ++ [(zero,1)])).getLast (by simp)) := by
    simpa [ramseyLiftValue, hz] using hrp
  obtain ⟨⟨k,z⟩,_,h₁,h₂⟩ :=
    ramseyLift_pathHit (ramseyLiftValue p q b) cap r (zero,0) _ hcell hlo hhi
  refine ⟨k,z+v*(k.val : ℤ)+w, ?_, ?_⟩
  · dsimp [ramseyLiftValue, r, b] at h₁
    push_cast
    nlinarith
  · dsimp [ramseyLiftValue, r, b] at h₂
    push_cast
    nlinarith


private theorem ramseyBound_of_numericCover (p q cap : ℚ) (m : ℕ)
    (hp : (0 : ℝ) < p) (hm : 0 < m) (hc : (0 : ℝ) ≤ cap)
    (hcover : ramseyLiftCover p q cap m) :
    ramseyMaxGap p m q ≤ cap := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨β,rfl⟩
  change ramseyCircleGap p m q β ≤ cap
  rw [ramseyCircleGap_eq_points]
  apply ramseyPoints_bound_of_coverage hp hc hm
  intro x
  obtain ⟨k,z,hu,hv⟩ := hcover β x
  exact ⟨k.val,k.isLt,z,hu,hv⟩

private theorem ramsey22Witness {p q beta left right cap : ℝ}
    (hp : 0 < p) (hleft : 0 ≤ left) (hright : right ≤ p) (width : right - left = cap)
    (canonical : ∀ k : Fin 22, ∃ w : ℤ,
      0 ≤ ramseyLiftValue p q beta (k,w) ∧ ramseyLiftValue p q beta (k,w) < p ∧
      (ramseyLiftValue p q beta (k,w) ≤ left ∨ right ≤ ramseyLiftValue p q beta (k,w))) :
    cap ≤ ramseyMaxGap p 22 q := by
  have bounded : BddAbove (Set.range (ramseyCircleGap p 22 q)) :=
    ⟨p, by rintro _ ⟨t,rfl⟩; exact ramseyCircleGap_le hp (by decide) _ _⟩
  have hgap : cap ≤ ramseyCircleGap p 22 q beta := by
    by_contra! h
    rw [ramseyCircleGap_eq_points] at h
    obtain ⟨k,hk,z,hl,hu⟩ := ramseyPoints_coverage hp
      (by decide : 0 < 22) (fun k => -q*(k : ℝ)^2-beta*(k : ℝ)) left
    obtain ⟨w,hw₀,hw₁,hw₂⟩ := canonical ⟨k,hk⟩
    dsimp [ramseyLiftValue] at hw₀ hw₁ hw₂
    rcases lt_trichotomy z w with hzw | hzw | hzw
    · have order : (z:ℝ)+1 ≤ w := by exact_mod_cast (show z+1≤w by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr order) hp.le]
    · subst z
      rcases hw₂ with hsmall | hlarge <;> linarith
    · have order : (w:ℝ)+1 ≤ z := by exact_mod_cast (show w+1≤z by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr order) hp.le]
  exact hgap.trans (le_csSup bounded ⟨beta, rfl⟩)

private def ramsey22Paths0Part0 : List (RamseyCell 22) := [
  ⟨(9/16), [(⟨9, by decide⟩,5), (⟨20, by decide⟩,24), (⟨8, by decide⟩,4), (⟨14, by decide⟩,12), (⟨12, by decide⟩,9), (⟨19, by decide⟩,22), (⟨3, by decide⟩,1), (⟨5, by decide⟩,2), (⟨15, by decide⟩,14), (⟨18, by decide⟩,20), (⟨16, by decide⟩,16), (⟨21, by decide⟩,27), (⟨17, by decide⟩,18), (⟨11, by decide⟩,8), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨13, by decide⟩,11), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨7, by decide⟩,4), (⟨4, by decide⟩,2)]⟩,
  ⟨(17/19), [(⟨12, by decide⟩,9), (⟨15, by decide⟩,14), (⟨21, by decide⟩,27), (⟨18, by decide⟩,20), (⟨16, by decide⟩,16), (⟨17, by decide⟩,18), (⟨5, by decide⟩,2), (⟨3, by decide⟩,1), (⟨11, by decide⟩,8), (⟨13, by decide⟩,11), (⟨20, by decide⟩,25), (⟨6, by decide⟩,3), (⟨2, by decide⟩,1), (⟨10, by decide⟩,7), (⟨7, by decide⟩,4), (⟨9, by decide⟩,6), (⟨14, by decide⟩,13), (⟨4, by decide⟩,2), (⟨8, by decide⟩,5), (⟨1, by decide⟩,1), (⟨19, by decide⟩,23)]⟩,
  ⟨1, [(⟨15, by decide⟩,14), (⟨21, by decide⟩,27), (⟨18, by decide⟩,20), (⟨16, by decide⟩,16), (⟨17, by decide⟩,18), (⟨5, by decide⟩,2), (⟨3, by decide⟩,1), (⟨11, by decide⟩,8), (⟨13, by decide⟩,11), (⟨20, by decide⟩,25), (⟨6, by decide⟩,3), (⟨10, by decide⟩,7), (⟨2, by decide⟩,1), (⟨7, by decide⟩,4), (⟨9, by decide⟩,6), (⟨14, by decide⟩,13), (⟨8, by decide⟩,5), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,23), (⟨12, by decide⟩,10)]⟩,
  ⟨(5/4), [(⟨11, by decide⟩,8), (⟨5, by decide⟩,2), (⟨20, by decide⟩,25), (⟨13, by decide⟩,11), (⟨3, by decide⟩,1), (⟨10, by decide⟩,7), (⟨6, by decide⟩,3), (⟨19, by decide⟩,23), (⟨14, by decide⟩,13), (⟨2, by decide⟩,1), (⟨9, by decide⟩,6), (⟨7, by decide⟩,4), (⟨8, by decide⟩,5), (⟨21, by decide⟩,28), (⟨12, by decide⟩,10), (⟨4, by decide⟩,2), (⟨18, by decide⟩,21), (⟨15, by decide⟩,15), (⟨1, by decide⟩,1), (⟨17, by decide⟩,19), (⟨16, by decide⟩,17)]⟩,
  ⟨(30/19), [(⟨5, by decide⟩,2), (⟨19, by decide⟩,23), (⟨3, by decide⟩,1), (⟨10, by decide⟩,7), (⟨14, by decide⟩,13), (⟨21, by decide⟩,28), (⟨6, by decide⟩,3), (⟨18, by decide⟩,21), (⟨9, by decide⟩,6), (⟨15, by decide⟩,15), (⟨7, by decide⟩,4), (⟨12, by decide⟩,10), (⟨8, by decide⟩,5), (⟨2, by decide⟩,1), (⟨17, by decide⟩,19), (⟨16, by decide⟩,17), (⟨4, by decide⟩,2), (⟨20, by decide⟩,26), (⟨1, by decide⟩,1), (⟨11, by decide⟩,9), (⟨13, by decide⟩,12)]⟩,
  ⟨(11/6), [(⟨5, by decide⟩,2), (⟨14, by decide⟩,13), (⟨10, by decide⟩,7), (⟨18, by decide⟩,21), (⟨3, by decide⟩,1), (⟨15, by decide⟩,15), (⟨6, by decide⟩,3), (⟨17, by decide⟩,19), (⟨12, by decide⟩,10), (⟨9, by decide⟩,6), (⟨16, by decide⟩,17), (⟨7, by decide⟩,4), (⟨8, by decide⟩,5), (⟨20, by decide⟩,26), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨13, by decide⟩,12), (⟨11, by decide⟩,9), (⟨1, by decide⟩,1), (⟨19, by decide⟩,24), (⟨21, by decide⟩,29)]⟩,
  ⟨2, [(⟨10, by decide⟩,7), (⟨15, by decide⟩,15), (⟨3, by decide⟩,1), (⟨17, by decide⟩,19), (⟨16, by decide⟩,17), (⟨12, by decide⟩,10), (⟨6, by decide⟩,3), (⟨9, by decide⟩,6), (⟨20, by decide⟩,26), (⟨7, by decide⟩,4), (⟨8, by decide⟩,5), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨13, by decide⟩,12), (⟨11, by decide⟩,9), (⟨19, by decide⟩,24), (⟨21, by decide⟩,29), (⟨1, by decide⟩,1), (⟨14, by decide⟩,14), (⟨5, by decide⟩,3), (⟨18, by decide⟩,22)]⟩,
  ⟨(41/16), [(⟨6, by decide⟩,3), (⟨3, by decide⟩,1), (⟨8, by decide⟩,5), (⟨19, by decide⟩,24), (⟨21, by decide⟩,29), (⟨7, by decide⟩,4), (⟨13, by decide⟩,12), (⟨11, by decide⟩,9), (⟨18, by decide⟩,22), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨14, by decide⟩,14), (⟨17, by decide⟩,20), (⟨15, by decide⟩,16), (⟨20, by decide⟩,27), (⟨16, by decide⟩,18), (⟨10, by decide⟩,8), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨12, by decide⟩,11), (⟨9, by decide⟩,7)]⟩,
  ⟨3, [(⟨3, by decide⟩,1), (⟨7, by decide⟩,4), (⟨13, by decide⟩,12), (⟨18, by decide⟩,22), (⟨11, by decide⟩,9), (⟨14, by decide⟩,14), (⟨17, by decide⟩,20), (⟨20, by decide⟩,27), (⟨15, by decide⟩,16), (⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨16, by decide⟩,18), (⟨10, by decide⟩,8), (⟨12, by decide⟩,11), (⟨5, by decide⟩,3), (⟨1, by decide⟩,1), (⟨21, by decide⟩,30), (⟨19, by decide⟩,25), (⟨9, by decide⟩,7), (⟨6, by decide⟩,4), (⟨8, by decide⟩,6)]⟩,
  ⟨(10/3), [(⟨15, by decide⟩,16), (⟨21, by decide⟩,30), (⟨19, by decide⟩,25), (⟨10, by decide⟩,8), (⟨12, by decide⟩,11), (⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨9, by decide⟩,7), (⟨5, by decide⟩,3), (⟨18, by decide⟩,23), (⟨13, by decide⟩,13), (⟨1, by decide⟩,1), (⟨8, by decide⟩,6), (⟨6, by decide⟩,4), (⟨20, by decide⟩,28), (⟨7, by decide⟩,5), (⟨11, by decide⟩,10), (⟨17, by decide⟩,21), (⟨14, by decide⟩,15), (⟨3, by decide⟩,2), (⟨16, by decide⟩,19)]⟩,
  ⟨(68/19), [(⟨10, by decide⟩,8), (⟨12, by decide⟩,11), (⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨18, by decide⟩,23), (⟨9, by decide⟩,7), (⟨13, by decide⟩,13), (⟨20, by decide⟩,28), (⟨5, by decide⟩,3), (⟨17, by decide⟩,21), (⟨8, by decide⟩,6), (⟨6, by decide⟩,4), (⟨14, by decide⟩,15), (⟨11, by decide⟩,10), (⟨7, by decide⟩,5), (⟨1, by decide⟩,1), (⟨16, by decide⟩,19), (⟨15, by decide⟩,17), (⟨3, by decide⟩,2), (⟨21, by decide⟩,31), (⟨19, by decide⟩,26)]⟩,
  ⟨(23/6), [(⟨18, by decide⟩,23), (⟨20, by decide⟩,28), (⟨4, by decide⟩,2), (⟨13, by decide⟩,13), (⟨9, by decide⟩,7), (⟨2, by decide⟩,1), (⟨17, by decide⟩,21), (⟨5, by decide⟩,3), (⟨14, by decide⟩,15), (⟨16, by decide⟩,19), (⟨8, by decide⟩,6), (⟨11, by decide⟩,10), (⟨15, by decide⟩,17), (⟨21, by decide⟩,31), (⟨6, by decide⟩,4), (⟨7, by decide⟩,5), (⟨19, by decide⟩,26), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨12, by decide⟩,12), (⟨10, by decide⟩,9)]⟩
]
private theorem ramsey22Paths0Part0_checked :
    ramseyCellCheck 17 1 4 (23/6) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Paths0Part0 = true := by decide +kernel

private def ramsey22Paths0Part1 : List (RamseyCell 22) := [
  ⟨4, [(⟨13, by decide⟩,13), (⟨4, by decide⟩,2), (⟨17, by decide⟩,21), (⟨9, by decide⟩,7), (⟨2, by decide⟩,1), (⟨14, by decide⟩,15), (⟨21, by decide⟩,31), (⟨16, by decide⟩,19), (⟨15, by decide⟩,17), (⟨5, by decide⟩,3), (⟨11, by decide⟩,10), (⟨8, by decide⟩,6), (⟨19, by decide⟩,26), (⟨6, by decide⟩,4), (⟨7, by decide⟩,5), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨12, by decide⟩,12), (⟨10, by decide⟩,9), (⟨18, by decide⟩,24), (⟨20, by decide⟩,29)]⟩,
  ⟨(91/20), [(⟨4, by decide⟩,2), (⟨11, by decide⟩,10), (⟨8, by decide⟩,6), (⟨5, by decide⟩,3), (⟨2, by decide⟩,1), (⟨7, by decide⟩,5), (⟨18, by decide⟩,24), (⟨20, by decide⟩,29), (⟨6, by decide⟩,4), (⟨12, by decide⟩,12), (⟨10, by decide⟩,9), (⟨17, by decide⟩,22), (⟨21, by decide⟩,32), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨13, by decide⟩,14), (⟨16, by decide⟩,20), (⟨14, by decide⟩,16), (⟨19, by decide⟩,27), (⟨15, by decide⟩,18), (⟨9, by decide⟩,8)]⟩,
  ⟨5, [(⟨20, by decide⟩,29), (⟨18, by decide⟩,24), (⟨8, by decide⟩,6), (⟨5, by decide⟩,3), (⟨7, by decide⟩,5), (⟨2, by decide⟩,1), (⟨6, by decide⟩,4), (⟨12, by decide⟩,12), (⟨21, by decide⟩,32), (⟨17, by decide⟩,22), (⟨10, by decide⟩,9), (⟨13, by decide⟩,14), (⟨16, by decide⟩,20), (⟨19, by decide⟩,27), (⟨14, by decide⟩,16), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨15, by decide⟩,18), (⟨9, by decide⟩,8), (⟨11, by decide⟩,11), (⟨4, by decide⟩,3)]⟩,
  ⟨(69/13), [(⟨5, by decide⟩,3), (⟨6, by decide⟩,4), (⟨10, by decide⟩,9), (⟨16, by decide⟩,20), (⟨13, by decide⟩,14), (⟨2, by decide⟩,1), (⟨15, by decide⟩,18), (⟨14, by decide⟩,16), (⟨20, by decide⟩,30), (⟨18, by decide⟩,25), (⟨9, by decide⟩,8), (⟨11, by decide⟩,11), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨21, by decide⟩,33), (⟨8, by decide⟩,7), (⟨17, by decide⟩,23), (⟨4, by decide⟩,3), (⟨12, by decide⟩,13), (⟨7, by decide⟩,6), (⟨19, by decide⟩,28)]⟩,
  ⟨(101/18), [(⟨20, by decide⟩,30), (⟨2, by decide⟩,1), (⟨18, by decide⟩,25), (⟨21, by decide⟩,33), (⟨9, by decide⟩,8), (⟨11, by decide⟩,11), (⟨3, by decide⟩,2), (⟨17, by decide⟩,23), (⟨1, by decide⟩,1), (⟨8, by decide⟩,7), (⟨19, by decide⟩,28), (⟨12, by decide⟩,13), (⟨4, by decide⟩,3), (⟨16, by decide⟩,21), (⟨7, by decide⟩,6), (⟨13, by decide⟩,15), (⟨10, by decide⟩,10), (⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨15, by decide⟩,19), (⟨14, by decide⟩,17)]⟩,
  ⟨(124/21), [(⟨2, by decide⟩,1), (⟨11, by decide⟩,11), (⟨9, by decide⟩,8), (⟨17, by decide⟩,23), (⟨19, by decide⟩,28), (⟨12, by decide⟩,13), (⟨3, by decide⟩,2), (⟨16, by decide⟩,21), (⟨8, by decide⟩,7), (⟨1, by decide⟩,1), (⟨13, by decide⟩,15), (⟨15, by decide⟩,19), (⟨20, by decide⟩,31), (⟨4, by decide⟩,3), (⟨14, by decide⟩,17), (⟨10, by decide⟩,10), (⟨7, by decide⟩,6), (⟨18, by decide⟩,26), (⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨21, by decide⟩,34)]⟩,
  ⟨6, [(⟨2, by decide⟩,1), (⟨11, by decide⟩,11), (⟨9, by decide⟩,8), (⟨17, by decide⟩,23), (⟨19, by decide⟩,28), (⟨12, by decide⟩,13), (⟨16, by decide⟩,21), (⟨3, by decide⟩,2), (⟨8, by decide⟩,7), (⟨20, by decide⟩,31), (⟨13, by decide⟩,15), (⟨15, by decide⟩,19), (⟨1, by decide⟩,1), (⟨14, by decide⟩,17), (⟨10, by decide⟩,10), (⟨4, by decide⟩,3), (⟨7, by decide⟩,6), (⟨18, by decide⟩,26), (⟨5, by decide⟩,4), (⟨21, by decide⟩,34), (⟨6, by decide⟩,5)]⟩,
  ⟨(131/20), [(⟨2, by decide⟩,1), (⟨12, by decide⟩,13), (⟨15, by decide⟩,19), (⟨13, by decide⟩,15), (⟨21, by decide⟩,34), (⟨18, by decide⟩,26), (⟨14, by decide⟩,17), (⟨8, by decide⟩,7), (⟨3, by decide⟩,2), (⟨10, by decide⟩,10), (⟨7, by decide⟩,6), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨17, by decide⟩,24), (⟨19, by decide⟩,29), (⟨5, by decide⟩,4), (⟨11, by decide⟩,12), (⟨9, by decide⟩,9), (⟨16, by decide⟩,22), (⟨20, by decide⟩,32)]⟩,
  ⟨7, [(⟨14, by decide⟩,17), (⟨8, by decide⟩,7), (⟨10, by decide⟩,10), (⟨3, by decide⟩,2), (⟨19, by decide⟩,29), (⟨17, by decide⟩,24), (⟨7, by decide⟩,6), (⟨4, by decide⟩,3), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨11, by decide⟩,12), (⟨20, by decide⟩,32), (⟨16, by decide⟩,22), (⟨9, by decide⟩,9), (⟨12, by decide⟩,14), (⟨21, by decide⟩,35), (⟨15, by decide⟩,20), (⟨18, by decide⟩,27), (⟨13, by decide⟩,16), (⟨2, by decide⟩,2)]⟩,
  ⟨(95/13), [(⟨20, by decide⟩,32), (⟨7, by decide⟩,6), (⟨3, by decide⟩,2), (⟨16, by decide⟩,22), (⟨21, by decide⟩,35), (⟨11, by decide⟩,12), (⟨6, by decide⟩,5), (⟨4, by decide⟩,3), (⟨18, by decide⟩,27), (⟨5, by decide⟩,4), (⟨9, by decide⟩,9), (⟨15, by decide⟩,20), (⟨12, by decide⟩,14), (⟨1, by decide⟩,1), (⟨14, by decide⟩,18), (⟨13, by decide⟩,16), (⟨19, by decide⟩,30), (⟨8, by decide⟩,8), (⟨17, by decide⟩,25), (⟨2, by decide⟩,2), (⟨10, by decide⟩,11)]⟩,
  ⟨(137/18), [(⟨7, by decide⟩,6), (⟨18, by decide⟩,27), (⟨11, by decide⟩,12), (⟨3, by decide⟩,2), (⟨15, by decide⟩,20), (⟨6, by decide⟩,5), (⟨12, by decide⟩,14), (⟨9, by decide⟩,9), (⟨4, by decide⟩,3), (⟨5, by decide⟩,4), (⟨14, by decide⟩,18), (⟨13, by decide⟩,16), (⟨19, by decide⟩,30), (⟨1, by decide⟩,1), (⟨17, by decide⟩,25), (⟨20, by decide⟩,33), (⟨8, by decide⟩,8), (⟨10, by decide⟩,11), (⟨21, by decide⟩,36), (⟨2, by decide⟩,2), (⟨16, by decide⟩,23)]⟩,
  ⟨(159/20), [(⟨12, by decide⟩,14), (⟨14, by decide⟩,18), (⟨19, by decide⟩,30), (⟨3, by decide⟩,2), (⟨13, by decide⟩,16), (⟨9, by decide⟩,9), (⟨6, by decide⟩,5), (⟨17, by decide⟩,25), (⟨4, by decide⟩,3), (⟨5, by decide⟩,4), (⟨20, by decide⟩,33), (⟨21, by decide⟩,36), (⟨1, by decide⟩,1), (⟨10, by decide⟩,11), (⟨8, by decide⟩,8), (⟨16, by decide⟩,23), (⟨18, by decide⟩,28), (⟨11, by decide⟩,13), (⟨2, by decide⟩,2), (⟨15, by decide⟩,21), (⟨7, by decide⟩,7)]⟩
]
private theorem ramsey22Paths0Part1_checked :
    ramseyCellCheck 17 1 4 (159/20) (⟨0, by decide⟩ : Fin 22) (23/6)
      ramsey22Paths0Part1 = true := by decide +kernel

private def ramsey22Paths0Part2 : List (RamseyCell 22) := [
  ⟨8, [(⟨9, by decide⟩,9), (⟨3, by decide⟩,2), (⟨17, by decide⟩,25), (⟨6, by decide⟩,5), (⟨20, by decide⟩,33), (⟨4, by decide⟩,3), (⟨5, by decide⟩,4), (⟨21, by decide⟩,36), (⟨10, by decide⟩,11), (⟨1, by decide⟩,1), (⟨16, by decide⟩,23), (⟨8, by decide⟩,8), (⟨18, by decide⟩,28), (⟨11, by decide⟩,13), (⟨15, by decide⟩,21), (⟨2, by decide⟩,2), (⟨7, by decide⟩,7), (⟨19, by decide⟩,31), (⟨12, by decide⟩,15), (⟨14, by decide⟩,19), (⟨13, by decide⟩,17)]⟩,
  ⟨(42/5), [(⟨3, by decide⟩,2), (⟨5, by decide⟩,4), (⟨4, by decide⟩,3), (⟨16, by decide⟩,23), (⟨18, by decide⟩,28), (⟨10, by decide⟩,11), (⟨8, by decide⟩,8), (⟨1, by decide⟩,1), (⟨15, by decide⟩,21), (⟨11, by decide⟩,13), (⟨19, by decide⟩,31), (⟨14, by decide⟩,19), (⟨7, by decide⟩,7), (⟨12, by decide⟩,15), (⟨2, by decide⟩,2), (⟨13, by decide⟩,17), (⟨17, by decide⟩,26), (⟨20, by decide⟩,34), (⟨9, by decide⟩,10), (⟨21, by decide⟩,37), (⟨6, by decide⟩,6)]⟩,
  ⟨(114/13), [(⟨5, by decide⟩,4), (⟨4, by decide⟩,3), (⟨10, by decide⟩,11), (⟨8, by decide⟩,8), (⟨19, by decide⟩,31), (⟨15, by decide⟩,21), (⟨11, by decide⟩,13), (⟨20, by decide⟩,34), (⟨14, by decide⟩,19), (⟨1, by decide⟩,1), (⟨17, by decide⟩,26), (⟨12, by decide⟩,15), (⟨21, by decide⟩,37), (⟨13, by decide⟩,17), (⟨7, by decide⟩,7), (⟨9, by decide⟩,10), (⟨2, by decide⟩,2), (⟨6, by decide⟩,6), (⟨18, by decide⟩,29), (⟨16, by decide⟩,24), (⟨3, by decide⟩,3)]⟩,
  ⟨9, [(⟨4, by decide⟩,3), (⟨10, by decide⟩,11), (⟨19, by decide⟩,31), (⟨15, by decide⟩,21), (⟨8, by decide⟩,8), (⟨11, by decide⟩,13), (⟨20, by decide⟩,34), (⟨14, by decide⟩,19), (⟨17, by decide⟩,26), (⟨21, by decide⟩,37), (⟨12, by decide⟩,15), (⟨1, by decide⟩,1), (⟨13, by decide⟩,17), (⟨7, by decide⟩,7), (⟨9, by decide⟩,10), (⟨2, by decide⟩,2), (⟨18, by decide⟩,29), (⟨16, by decide⟩,24), (⟨6, by decide⟩,6), (⟨3, by decide⟩,3), (⟨5, by decide⟩,5)]⟩,
  ⟨(121/13), [(⟨11, by decide⟩,13), (⟨13, by decide⟩,17), (⟨12, by decide⟩,15), (⟨18, by decide⟩,29), (⟨7, by decide⟩,7), (⟨16, by decide⟩,24), (⟨1, by decide⟩,1), (⟨9, by decide⟩,10), (⟨19, by decide⟩,32), (⟨6, by decide⟩,6), (⟨2, by decide⟩,2), (⟨15, by decide⟩,22), (⟨10, by decide⟩,12), (⟨20, by decide⟩,35), (⟨21, by decide⟩,38), (⟨5, by decide⟩,5), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨17, by decide⟩,27), (⟨8, by decide⟩,9), (⟨14, by decide⟩,20)]⟩,
  ⟨(173/18), [(⟨16, by decide⟩,24), (⟨19, by decide⟩,32), (⟨7, by decide⟩,7), (⟨9, by decide⟩,10), (⟨20, by decide⟩,35), (⟨1, by decide⟩,1), (⟨21, by decide⟩,38), (⟨15, by decide⟩,22), (⟨6, by decide⟩,6), (⟨17, by decide⟩,27), (⟨10, by decide⟩,12), (⟨2, by decide⟩,2), (⟨14, by decide⟩,20), (⟨5, by decide⟩,5), (⟨11, by decide⟩,14), (⟨8, by decide⟩,9), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨13, by decide⟩,18), (⟨12, by decide⟩,16), (⟨18, by decide⟩,30)]⟩,
  ⟨(209/21), [(⟨9, by decide⟩,10), (⟨7, by decide⟩,7), (⟨15, by decide⟩,22), (⟨17, by decide⟩,27), (⟨10, by decide⟩,12), (⟨1, by decide⟩,1), (⟨14, by decide⟩,20), (⟨6, by decide⟩,6), (⟨11, by decide⟩,14), (⟨13, by decide⟩,18), (⟨18, by decide⟩,30), (⟨2, by decide⟩,2), (⟨12, by decide⟩,16), (⟨8, by decide⟩,9), (⟨5, by decide⟩,5), (⟨16, by decide⟩,25), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨19, by decide⟩,33), (⟨20, by decide⟩,36), (⟨21, by decide⟩,39)]⟩,
  ⟨10, [(⟨7, by decide⟩,7), (⟨17, by decide⟩,27), (⟨10, by decide⟩,12), (⟨14, by decide⟩,20), (⟨1, by decide⟩,1), (⟨6, by decide⟩,6), (⟨18, by decide⟩,30), (⟨11, by decide⟩,14), (⟨13, by decide⟩,18), (⟨12, by decide⟩,16), (⟨8, by decide⟩,9), (⟨16, by decide⟩,25), (⟨2, by decide⟩,2), (⟨5, by decide⟩,5), (⟨19, by decide⟩,33), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨20, by decide⟩,36), (⟨21, by decide⟩,39), (⟨9, by decide⟩,11), (⟨15, by decide⟩,23)]⟩,
  ⟨(52/5), [(⟨14, by decide⟩,20), (⟨10, by decide⟩,12), (⟨18, by decide⟩,30), (⟨13, by decide⟩,18), (⟨6, by decide⟩,6), (⟨11, by decide⟩,14), (⟨1, by decide⟩,1), (⟨12, by decide⟩,16), (⟨16, by decide⟩,25), (⟨19, by decide⟩,33), (⟨8, by decide⟩,9), (⟨21, by decide⟩,39), (⟨20, by decide⟩,36), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨15, by decide⟩,23), (⟨17, by decide⟩,28), (⟨9, by decide⟩,11), (⟨7, by decide⟩,8)]⟩,
  ⟨(140/13), [(⟨16, by decide⟩,25), (⟨21, by decide⟩,39), (⟨11, by decide⟩,14), (⟨20, by decide⟩,36), (⟨12, by decide⟩,16), (⟨6, by decide⟩,6), (⟨8, by decide⟩,9), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨17, by decide⟩,28), (⟨15, by decide⟩,23), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨9, by decide⟩,11), (⟨7, by decide⟩,8), (⟨18, by decide⟩,31), (⟨14, by decide⟩,21), (⟨10, by decide⟩,13), (⟨19, by decide⟩,34), (⟨13, by decide⟩,19)]⟩,
  ⟨11, [(⟨12, by decide⟩,16), (⟨6, by decide⟩,6), (⟨8, by decide⟩,9), (⟨1, by decide⟩,1), (⟨17, by decide⟩,28), (⟨15, by decide⟩,23), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨9, by decide⟩,11), (⟨18, by decide⟩,31), (⟨14, by decide⟩,21), (⟨7, by decide⟩,8), (⟨10, by decide⟩,13), (⟨19, by decide⟩,34), (⟨21, by decide⟩,40), (⟨13, by decide⟩,19), (⟨16, by decide⟩,26), (⟨20, by decide⟩,37), (⟨11, by decide⟩,15)]⟩,
  ⟨(147/13), [(⟨8, by decide⟩,9), (⟨18, by decide⟩,31), (⟨5, by decide⟩,5), (⟨1, by decide⟩,1), (⟨14, by decide⟩,21), (⟨9, by decide⟩,11), (⟨21, by decide⟩,40), (⟨19, by decide⟩,34), (⟨20, by decide⟩,37), (⟨4, by decide⟩,4), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨16, by decide⟩,26), (⟨7, by decide⟩,8), (⟨13, by decide⟩,19), (⟨10, by decide⟩,13), (⟨12, by decide⟩,17), (⟨11, by decide⟩,15), (⟨17, by decide⟩,29), (⟨6, by decide⟩,7), (⟨15, by decide⟩,24)]⟩
]
private theorem ramsey22Paths0Part2_checked :
    ramseyCellCheck 17 1 4 (147/13) (⟨0, by decide⟩ : Fin 22) (159/20)
      ramsey22Paths0Part2 = true := by decide +kernel

private def ramsey22Paths0Part3 : List (RamseyCell 22) := [
  ⟨(233/20), [(⟨14, by decide⟩,21), (⟨5, by decide⟩,5), (⟨16, by decide⟩,26), (⟨9, by decide⟩,11), (⟨1, by decide⟩,1), (⟨13, by decide⟩,19), (⟨4, by decide⟩,4), (⟨10, by decide⟩,13), (⟨7, by decide⟩,8), (⟨2, by decide⟩,2), (⟨12, by decide⟩,17), (⟨3, by decide⟩,3), (⟨11, by decide⟩,15), (⟨17, by decide⟩,29), (⟨15, by decide⟩,24), (⟨18, by decide⟩,32), (⟨6, by decide⟩,7), (⟨8, by decide⟩,10), (⟨21, by decide⟩,41), (⟨19, by decide⟩,35), (⟨20, by decide⟩,38)]⟩,
  ⟨12, [(⟨5, by decide⟩,5), (⟨10, by decide⟩,13), (⟨17, by decide⟩,29), (⟨12, by decide⟩,17), (⟨11, by decide⟩,15), (⟨7, by decide⟩,8), (⟨1, by decide⟩,1), (⟨4, by decide⟩,4), (⟨15, by decide⟩,24), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨18, by decide⟩,32), (⟨21, by decide⟩,41), (⟨19, by decide⟩,35), (⟨20, by decide⟩,38), (⟨8, by decide⟩,10), (⟨6, by decide⟩,7), (⟨14, by decide⟩,22), (⟨16, by decide⟩,27), (⟨9, by decide⟩,12), (⟨13, by decide⟩,20)]⟩,
  ⟨(238/19), [(⟨7, by decide⟩,8), (⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨14, by decide⟩,22), (⟨16, by decide⟩,27), (⟨8, by decide⟩,10), (⟨6, by decide⟩,7), (⟨13, by decide⟩,20), (⟨17, by decide⟩,30), (⟨9, by decide⟩,12), (⟨12, by decide⟩,18), (⟨21, by decide⟩,42), (⟨10, by decide⟩,14), (⟨15, by decide⟩,25), (⟨18, by decide⟩,33), (⟨5, by decide⟩,6), (⟨11, by decide⟩,16), (⟨20, by decide⟩,39), (⟨19, by decide⟩,36)]⟩,
  ⟨(194/15), [(⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨8, by decide⟩,10), (⟨2, by decide⟩,2), (⟨17, by decide⟩,30), (⟨13, by decide⟩,20), (⟨21, by decide⟩,42), (⟨6, by decide⟩,7), (⟨18, by decide⟩,33), (⟨9, by decide⟩,12), (⟨20, by decide⟩,39), (⟨15, by decide⟩,25), (⟨19, by decide⟩,36), (⟨12, by decide⟩,18), (⟨10, by decide⟩,14), (⟨11, by decide⟩,16), (⟨5, by decide⟩,6), (⟨7, by decide⟩,9), (⟨16, by decide⟩,28), (⟨14, by decide⟩,23)]⟩,
  ⟨13, [(⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨17, by decide⟩,30), (⟨3, by decide⟩,3), (⟨8, by decide⟩,10), (⟨21, by decide⟩,42), (⟨2, by decide⟩,2), (⟨13, by decide⟩,20), (⟨6, by decide⟩,7), (⟨18, by decide⟩,33), (⟨20, by decide⟩,39), (⟨9, by decide⟩,12), (⟨19, by decide⟩,36), (⟨15, by decide⟩,25), (⟨12, by decide⟩,18), (⟨10, by decide⟩,14), (⟨11, by decide⟩,16), (⟨5, by decide⟩,6), (⟨7, by decide⟩,9), (⟨16, by decide⟩,28), (⟨14, by decide⟩,23)]⟩,
  ⟨(215/16), [(⟨19, by decide⟩,36), (⟨8, by decide⟩,10), (⟨15, by decide⟩,25), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨12, by decide⟩,18), (⟨2, by decide⟩,2), (⟨6, by decide⟩,7), (⟨9, by decide⟩,12), (⟨11, by decide⟩,16), (⟨10, by decide⟩,14), (⟨16, by decide⟩,28), (⟨14, by decide⟩,23), (⟨5, by decide⟩,6), (⟨7, by decide⟩,9), (⟨21, by decide⟩,43), (⟨17, by decide⟩,31), (⟨20, by decide⟩,40), (⟨4, by decide⟩,5), (⟨18, by decide⟩,34), (⟨13, by decide⟩,21)]⟩,
  ⟨(83/6), [(⟨9, by decide⟩,12), (⟨3, by decide⟩,3), (⟨6, by decide⟩,7), (⟨11, by decide⟩,16), (⟨1, by decide⟩,1), (⟨10, by decide⟩,14), (⟨2, by decide⟩,2), (⟨16, by decide⟩,28), (⟨14, by decide⟩,23), (⟨21, by decide⟩,43), (⟨17, by decide⟩,31), (⟨20, by decide⟩,40), (⟨7, by decide⟩,9), (⟨5, by decide⟩,6), (⟨18, by decide⟩,34), (⟨19, by decide⟩,37), (⟨13, by decide⟩,21), (⟨15, by decide⟩,26), (⟨8, by decide⟩,11), (⟨4, by decide⟩,5), (⟨12, by decide⟩,19)]⟩,
  ⟨14, [(⟨11, by decide⟩,16), (⟨6, by decide⟩,7), (⟨3, by decide⟩,3), (⟨16, by decide⟩,28), (⟨10, by decide⟩,14), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨21, by decide⟩,43), (⟨14, by decide⟩,23), (⟨17, by decide⟩,31), (⟨20, by decide⟩,40), (⟨18, by decide⟩,34), (⟨19, by decide⟩,37), (⟨7, by decide⟩,9), (⟨5, by decide⟩,6), (⟨13, by decide⟩,21), (⟨15, by decide⟩,26), (⟨8, by decide⟩,11), (⟨4, by decide⟩,5), (⟨12, by decide⟩,19), (⟨9, by decide⟩,13)]⟩,
  ⟨(72/5), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨13, by decide⟩,21), (⟨15, by decide⟩,26), (⟨7, by decide⟩,9), (⟨5, by decide⟩,6), (⟨12, by decide⟩,19), (⟨8, by decide⟩,11), (⟨21, by decide⟩,44), (⟨16, by decide⟩,29), (⟨11, by decide⟩,17), (⟨4, by decide⟩,5), (⟨9, by decide⟩,13), (⟨10, by decide⟩,15), (⟨14, by decide⟩,24), (⟨20, by decide⟩,41), (⟨17, by decide⟩,32), (⟨6, by decide⟩,8), (⟨19, by decide⟩,38), (⟨18, by decide⟩,35), (⟨3, by decide⟩,4)]⟩,
  ⟨(192/13), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨21, by decide⟩,44), (⟨7, by decide⟩,9), (⟨5, by decide⟩,6), (⟨16, by decide⟩,29), (⟨12, by decide⟩,19), (⟨20, by decide⟩,41), (⟨8, by decide⟩,11), (⟨17, by decide⟩,32), (⟨11, by decide⟩,17), (⟨14, by decide⟩,24), (⟨19, by decide⟩,38), (⟨9, by decide⟩,13), (⟨18, by decide⟩,35), (⟨10, by decide⟩,15), (⟨4, by decide⟩,5), (⟨6, by decide⟩,8), (⟨3, by decide⟩,4), (⟨15, by decide⟩,27), (⟨13, by decide⟩,22)]⟩,
  ⟨15, [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨17, by decide⟩,32), (⟨19, by decide⟩,38), (⟨5, by decide⟩,6), (⟨18, by decide⟩,35), (⟨14, by decide⟩,24), (⟨8, by decide⟩,11), (⟨11, by decide⟩,17), (⟨9, by decide⟩,13), (⟨10, by decide⟩,15), (⟨4, by decide⟩,5), (⟨15, by decide⟩,27), (⟨6, by decide⟩,8), (⟨21, by decide⟩,45), (⟨13, by decide⟩,22), (⟨3, by decide⟩,4), (⟨16, by decide⟩,30), (⟨20, by decide⟩,42), (⟨7, by decide⟩,10), (⟨12, by decide⟩,20)]⟩,
  ⟨(249/16), [(⟨8, by decide⟩,11), (⟨5, by decide⟩,6), (⟨1, by decide⟩,1), (⟨10, by decide⟩,15), (⟨21, by decide⟩,45), (⟨9, by decide⟩,13), (⟨15, by decide⟩,27), (⟨13, by decide⟩,22), (⟨20, by decide⟩,42), (⟨4, by decide⟩,5), (⟨6, by decide⟩,8), (⟨16, by decide⟩,30), (⟨19, by decide⟩,39), (⟨17, by decide⟩,33), (⟨18, by decide⟩,36), (⟨12, by decide⟩,20), (⟨3, by decide⟩,4), (⟨7, by decide⟩,10), (⟨14, by decide⟩,25), (⟨11, by decide⟩,18), (⟨2, by decide⟩,3)]⟩
]
private theorem ramsey22Paths0Part3_checked :
    ramseyCellCheck 17 1 4 (249/16) (⟨0, by decide⟩ : Fin 22) (147/13)
      ramsey22Paths0Part3 = true := by decide +kernel

private def ramsey22Paths0Part4 : List (RamseyCell 22) := [
  ⟨(159/10), [(⟨1, by decide⟩,1), (⟨13, by decide⟩,22), (⟨16, by decide⟩,30), (⟨19, by decide⟩,39), (⟨17, by decide⟩,33), (⟨18, by decide⟩,36), (⟨6, by decide⟩,8), (⟨4, by decide⟩,5), (⟨12, by decide⟩,20), (⟨14, by decide⟩,25), (⟨21, by decide⟩,46), (⟨7, by decide⟩,10), (⟨3, by decide⟩,4), (⟨11, by decide⟩,18), (⟨8, by decide⟩,12), (⟨10, by decide⟩,16), (⟨15, by decide⟩,28), (⟨5, by decide⟩,7), (⟨9, by decide⟩,14), (⟨2, by decide⟩,3), (⟨20, by decide⟩,43)]⟩,
  ⟨16, [(⟨1, by decide⟩,1), (⟨16, by decide⟩,30), (⟨19, by decide⟩,39), (⟨17, by decide⟩,33), (⟨18, by decide⟩,36), (⟨6, by decide⟩,8), (⟨4, by decide⟩,5), (⟨12, by decide⟩,20), (⟨14, by decide⟩,25), (⟨21, by decide⟩,46), (⟨7, by decide⟩,10), (⟨11, by decide⟩,18), (⟨3, by decide⟩,4), (⟨8, by decide⟩,12), (⟨10, by decide⟩,16), (⟨15, by decide⟩,28), (⟨9, by decide⟩,14), (⟨5, by decide⟩,7), (⟨2, by decide⟩,3), (⟨20, by decide⟩,43), (⟨13, by decide⟩,23)]⟩,
  ⟨(65/4), [(⟨12, by decide⟩,20), (⟨6, by decide⟩,8), (⟨21, by decide⟩,46), (⟨14, by decide⟩,25), (⟨4, by decide⟩,5), (⟨11, by decide⟩,18), (⟨7, by decide⟩,10), (⟨20, by decide⟩,43), (⟨15, by decide⟩,28), (⟨3, by decide⟩,4), (⟨10, by decide⟩,16), (⟨8, by decide⟩,12), (⟨9, by decide⟩,14), (⟨13, by decide⟩,23), (⟨5, by decide⟩,7), (⟨19, by decide⟩,40), (⟨16, by decide⟩,31), (⟨2, by decide⟩,3), (⟨18, by decide⟩,37), (⟨17, by decide⟩,34), (⟨1, by decide⟩,2)]⟩,
  ⟨(315/19), [(⟨6, by decide⟩,8), (⟨4, by decide⟩,5), (⟨20, by decide⟩,43), (⟨11, by decide⟩,18), (⟨15, by decide⟩,28), (⟨7, by decide⟩,10), (⟨19, by decide⟩,40), (⟨10, by decide⟩,16), (⟨8, by decide⟩,12), (⟨16, by decide⟩,31), (⟨13, by decide⟩,23), (⟨9, by decide⟩,14), (⟨3, by decide⟩,4), (⟨18, by decide⟩,37), (⟨17, by decide⟩,34), (⟨5, by decide⟩,7), (⟨21, by decide⟩,47), (⟨2, by decide⟩,3), (⟨12, by decide⟩,21), (⟨1, by decide⟩,2), (⟨14, by decide⟩,26)]⟩,
  ⟨(305/18), [(⟨19, by decide⟩,40), (⟨11, by decide⟩,18), (⟨4, by decide⟩,5), (⟨16, by decide⟩,31), (⟨18, by decide⟩,37), (⟨7, by decide⟩,10), (⟨17, by decide⟩,34), (⟨13, by decide⟩,23), (⟨10, by decide⟩,16), (⟨8, by decide⟩,12), (⟨21, by decide⟩,47), (⟨9, by decide⟩,14), (⟨3, by decide⟩,4), (⟨5, by decide⟩,7), (⟨14, by decide⟩,26), (⟨12, by decide⟩,21), (⟨20, by decide⟩,44), (⟨2, by decide⟩,3), (⟨1, by decide⟩,2), (⟨6, by decide⟩,9), (⟨15, by decide⟩,29)]⟩,
  ⟨17, [(⟨16, by decide⟩,31), (⟨18, by decide⟩,37), (⟨4, by decide⟩,5), (⟨17, by decide⟩,34), (⟨13, by decide⟩,23), (⟨7, by decide⟩,10), (⟨10, by decide⟩,16), (⟨21, by decide⟩,47), (⟨8, by decide⟩,12), (⟨9, by decide⟩,14), (⟨3, by decide⟩,4), (⟨5, by decide⟩,7), (⟨14, by decide⟩,26), (⟨20, by decide⟩,44), (⟨12, by decide⟩,21), (⟨2, by decide⟩,3), (⟨15, by decide⟩,29), (⟨19, by decide⟩,41), (⟨6, by decide⟩,9), (⟨1, by decide⟩,2), (⟨11, by decide⟩,19)]⟩
]
private theorem ramsey22Paths0Part4_checked :
    ramseyCellCheck 17 1 4 17 (⟨0, by decide⟩ : Fin 22) (249/16)
      ramsey22Paths0Part4 = true := by decide +kernel

private def ramsey22Join0Part0 := ramsey22Paths0Part0 ++ ramsey22Paths0Part1
private theorem ramsey22Join0Part0_checked :
    ramseyCellCheck 17 1 4 (159/20) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join0Part0 = true := ramseyCellCheck_append ramsey22Paths0Part0_checked ramsey22Paths0Part1_checked

private def ramsey22Join0Part1 := ramsey22Paths0Part2 ++ ramsey22Paths0Part3
private theorem ramsey22Join0Part1_checked :
    ramseyCellCheck 17 1 4 (249/16) (⟨0, by decide⟩ : Fin 22) (159/20)
      ramsey22Join0Part1 = true := ramseyCellCheck_append ramsey22Paths0Part2_checked ramsey22Paths0Part3_checked

private def ramsey22Join0Part2 := ramsey22Join0Part0 ++ ramsey22Join0Part1
private theorem ramsey22Join0Part2_checked :
    ramseyCellCheck 17 1 4 (249/16) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join0Part2 = true := ramseyCellCheck_append ramsey22Join0Part0_checked ramsey22Join0Part1_checked

private def ramsey22Join0Part3 := ramsey22Join0Part2 ++ ramsey22Paths0Part4
private theorem ramsey22Join0Part3_checked :
    ramseyCellCheck 17 1 4 17 (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join0Part3 = true := ramseyCellCheck_append ramsey22Join0Part2_checked ramsey22Paths0Part4_checked

private theorem ramsey22Row0 : ramseyMaxGap 17 22 1 = 4 := by
  apply le_antisymm
  · have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramsey22Join0Part3_checked
    have h := ramseyBound_of_numericCover 17 1 4 22 (by norm_num)
      (by decide) (by norm_num) hcover
    norm_num at h
    exact h
  · apply ramsey22Witness (p := 17) (q := 1) (beta := 17)
      (left := 4) (right := 8) <;> try norm_num
    intro k
    fin_cases k
    · exact ⟨0, by norm_num [ramseyLiftValue]⟩
    · exact ⟨2, by norm_num [ramseyLiftValue]⟩
    · exact ⟨3, by norm_num [ramseyLiftValue]⟩
    · exact ⟨4, by norm_num [ramseyLiftValue]⟩
    · exact ⟨5, by norm_num [ramseyLiftValue]⟩
    · exact ⟨7, by norm_num [ramseyLiftValue]⟩
    · exact ⟨9, by norm_num [ramseyLiftValue]⟩
    · exact ⟨10, by norm_num [ramseyLiftValue]⟩
    · exact ⟨12, by norm_num [ramseyLiftValue]⟩
    · exact ⟨14, by norm_num [ramseyLiftValue]⟩
    · exact ⟨16, by norm_num [ramseyLiftValue]⟩
    · exact ⟨19, by norm_num [ramseyLiftValue]⟩
    · exact ⟨21, by norm_num [ramseyLiftValue]⟩
    · exact ⟨23, by norm_num [ramseyLiftValue]⟩
    · exact ⟨26, by norm_num [ramseyLiftValue]⟩
    · exact ⟨29, by norm_num [ramseyLiftValue]⟩
    · exact ⟨32, by norm_num [ramseyLiftValue]⟩
    · exact ⟨34, by norm_num [ramseyLiftValue]⟩
    · exact ⟨38, by norm_num [ramseyLiftValue]⟩
    · exact ⟨41, by norm_num [ramseyLiftValue]⟩
    · exact ⟨44, by norm_num [ramseyLiftValue]⟩
    · exact ⟨47, by norm_num [ramseyLiftValue]⟩

private def ramsey22Paths1Part0 : List (RamseyCell 22) := [
  ⟨(4/13), [(⟨12, by decide⟩,17), (⟨21, by decide⟩,52), (⟨5, by decide⟩,3), (⟨13, by decide⟩,20), (⟨4, by decide⟩,2), (⟨10, by decide⟩,12), (⟨7, by decide⟩,6), (⟨9, by decide⟩,10), (⟨8, by decide⟩,8), (⟨19, by decide⟩,43), (⟨15, by decide⟩,27), (⟨2, by decide⟩,1), (⟨11, by decide⟩,15), (⟨6, by decide⟩,5), (⟨18, by decide⟩,39), (⟨16, by decide⟩,31), (⟨20, by decide⟩,48), (⟨14, by decide⟩,24), (⟨1, by decide⟩,1), (⟨17, by decide⟩,35), (⟨3, by decide⟩,2)]⟩,
  ⟨(2/3), [(⟨4, by decide⟩,2), (⟨7, by decide⟩,6), (⟨15, by decide⟩,27), (⟨9, by decide⟩,10), (⟨8, by decide⟩,8), (⟨18, by decide⟩,39), (⟨20, by decide⟩,48), (⟨16, by decide⟩,31), (⟨11, by decide⟩,15), (⟨2, by decide⟩,1), (⟨17, by decide⟩,35), (⟨21, by decide⟩,53), (⟨14, by decide⟩,24), (⟨6, by decide⟩,5), (⟨12, by decide⟩,18), (⟨13, by decide⟩,21), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨5, by decide⟩,4), (⟨10, by decide⟩,13), (⟨19, by decide⟩,44)]⟩,
  ⟨(11/12), [(⟨9, by decide⟩,10), (⟨20, by decide⟩,48), (⟨18, by decide⟩,39), (⟨8, by decide⟩,8), (⟨16, by decide⟩,31), (⟨21, by decide⟩,53), (⟨17, by decide⟩,35), (⟨11, by decide⟩,15), (⟨14, by decide⟩,24), (⟨2, by decide⟩,1), (⟨6, by decide⟩,5), (⟨12, by decide⟩,18), (⟨13, by decide⟩,21), (⟨19, by decide⟩,44), (⟨10, by decide⟩,13), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨15, by decide⟩,28), (⟨7, by decide⟩,7), (⟨4, by decide⟩,3)]⟩,
  ⟨1, [(⟨16, by decide⟩,31), (⟨8, by decide⟩,8), (⟨17, by decide⟩,35), (⟨11, by decide⟩,15), (⟨14, by decide⟩,24), (⟨12, by decide⟩,18), (⟨2, by decide⟩,1), (⟨13, by decide⟩,21), (⟨6, by decide⟩,5), (⟨19, by decide⟩,44), (⟨10, by decide⟩,13), (⟨15, by decide⟩,28), (⟨3, by decide⟩,2), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨7, by decide⟩,7), (⟨20, by decide⟩,49), (⟨4, by decide⟩,3), (⟨18, by decide⟩,40), (⟨9, by decide⟩,11), (⟨21, by decide⟩,54)]⟩,
  ⟨(11/8), [(⟨11, by decide⟩,15), (⟨13, by decide⟩,21), (⟨19, by decide⟩,44), (⟨12, by decide⟩,18), (⟨6, by decide⟩,5), (⟨2, by decide⟩,1), (⟨15, by decide⟩,28), (⟨10, by decide⟩,13), (⟨20, by decide⟩,49), (⟨18, by decide⟩,40), (⟨21, by decide⟩,54), (⟨5, by decide⟩,4), (⟨3, by decide⟩,2), (⟨7, by decide⟩,7), (⟨16, by decide⟩,32), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨17, by decide⟩,36), (⟨9, by decide⟩,11), (⟨8, by decide⟩,9), (⟨14, by decide⟩,25)]⟩,
  ⟨(5/3), [(⟨12, by decide⟩,18), (⟨20, by decide⟩,49), (⟨15, by decide⟩,28), (⟨6, by decide⟩,5), (⟨21, by decide⟩,54), (⟨18, by decide⟩,40), (⟨2, by decide⟩,1), (⟨10, by decide⟩,13), (⟨16, by decide⟩,32), (⟨17, by decide⟩,36), (⟨5, by decide⟩,4), (⟨7, by decide⟩,7), (⟨3, by decide⟩,2), (⟨9, by decide⟩,11), (⟨14, by decide⟩,25), (⟨4, by decide⟩,3), (⟨8, by decide⟩,9), (⟨1, by decide⟩,1), (⟨11, by decide⟩,16), (⟨19, by decide⟩,45), (⟨13, by decide⟩,22)]⟩,
  ⟨(29/15), [(⟨6, by decide⟩,5), (⟨10, by decide⟩,13), (⟨16, by decide⟩,32), (⟨17, by decide⟩,36), (⟨2, by decide⟩,1), (⟨14, by decide⟩,25), (⟨7, by decide⟩,7), (⟨9, by decide⟩,11), (⟨5, by decide⟩,4), (⟨19, by decide⟩,45), (⟨11, by decide⟩,16), (⟨3, by decide⟩,2), (⟨8, by decide⟩,9), (⟨4, by decide⟩,3), (⟨13, by decide⟩,22), (⟨1, by decide⟩,1), (⟨12, by decide⟩,19), (⟨20, by decide⟩,50), (⟨21, by decide⟩,55), (⟨15, by decide⟩,29), (⟨18, by decide⟩,41)]⟩,
  ⟨2, [(⟨6, by decide⟩,5), (⟨16, by decide⟩,32), (⟨17, by decide⟩,36), (⟨10, by decide⟩,13), (⟨2, by decide⟩,1), (⟨14, by decide⟩,25), (⟨19, by decide⟩,45), (⟨7, by decide⟩,7), (⟨9, by decide⟩,11), (⟨5, by decide⟩,4), (⟨11, by decide⟩,16), (⟨8, by decide⟩,9), (⟨3, by decide⟩,2), (⟨4, by decide⟩,3), (⟨13, by decide⟩,22), (⟨12, by decide⟩,19), (⟨20, by decide⟩,50), (⟨1, by decide⟩,1), (⟨21, by decide⟩,55), (⟨15, by decide⟩,29), (⟨18, by decide⟩,41)]⟩,
  ⟨(16/7), [(⟨6, by decide⟩,5), (⟨19, by decide⟩,45), (⟨14, by decide⟩,25), (⟨2, by decide⟩,1), (⟨9, by decide⟩,11), (⟨7, by decide⟩,7), (⟨11, by decide⟩,16), (⟨5, by decide⟩,4), (⟨20, by decide⟩,50), (⟨8, by decide⟩,9), (⟨13, by decide⟩,22), (⟨21, by decide⟩,55), (⟨12, by decide⟩,19), (⟨3, by decide⟩,2), (⟨4, by decide⟩,3), (⟨18, by decide⟩,41), (⟨15, by decide⟩,29), (⟨1, by decide⟩,1), (⟨17, by decide⟩,37), (⟨16, by decide⟩,33), (⟨10, by decide⟩,14)]⟩,
  ⟨(38/15), [(⟨14, by decide⟩,25), (⟨20, by decide⟩,50), (⟨9, by decide⟩,11), (⟨2, by decide⟩,1), (⟨21, by decide⟩,55), (⟨11, by decide⟩,16), (⟨7, by decide⟩,7), (⟨13, by decide⟩,22), (⟨5, by decide⟩,4), (⟨8, by decide⟩,9), (⟨12, by decide⟩,19), (⟨18, by decide⟩,41), (⟨15, by decide⟩,29), (⟨3, by decide⟩,2), (⟨4, by decide⟩,3), (⟨17, by decide⟩,37), (⟨16, by decide⟩,33), (⟨1, by decide⟩,1), (⟨10, by decide⟩,14), (⟨19, by decide⟩,46), (⟨6, by decide⟩,6)]⟩,
  ⟨(17/6), [(⟨11, by decide⟩,16), (⟨18, by decide⟩,41), (⟨9, by decide⟩,11), (⟨13, by decide⟩,22), (⟨7, by decide⟩,7), (⟨15, by decide⟩,29), (⟨12, by decide⟩,19), (⟨8, by decide⟩,9), (⟨2, by decide⟩,1), (⟨5, by decide⟩,4), (⟨17, by decide⟩,37), (⟨16, by decide⟩,33), (⟨3, by decide⟩,2), (⟨4, by decide⟩,3), (⟨19, by decide⟩,46), (⟨10, by decide⟩,14), (⟨1, by decide⟩,1), (⟨14, by decide⟩,26), (⟨20, by decide⟩,51), (⟨21, by decide⟩,56), (⟨6, by decide⟩,6)]⟩,
  ⟨3, [(⟨12, by decide⟩,19), (⟨7, by decide⟩,7), (⟨8, by decide⟩,9), (⟨17, by decide⟩,37), (⟨16, by decide⟩,33), (⟨2, by decide⟩,1), (⟨5, by decide⟩,4), (⟨19, by decide⟩,46), (⟨3, by decide⟩,2), (⟨4, by decide⟩,3), (⟨10, by decide⟩,14), (⟨20, by decide⟩,51), (⟨21, by decide⟩,56), (⟨14, by decide⟩,26), (⟨1, by decide⟩,1), (⟨6, by decide⟩,6), (⟨18, by decide⟩,42), (⟨11, by decide⟩,17), (⟨13, by decide⟩,23), (⟨9, by decide⟩,12), (⟨15, by decide⟩,30)]⟩
]
private theorem ramsey22Paths1Part0_checked :
    ramseyCellCheck 17 2 4 3 (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Paths1Part0 = true := by decide +kernel

private def ramsey22Paths1Part1 : List (RamseyCell 22) := [
  ⟨(23/7), [(⟨8, by decide⟩,9), (⟨19, by decide⟩,46), (⟨5, by decide⟩,4), (⟨2, by decide⟩,1), (⟨21, by decide⟩,56), (⟨20, by decide⟩,51), (⟨14, by decide⟩,26), (⟨4, by decide⟩,3), (⟨3, by decide⟩,2), (⟨10, by decide⟩,14), (⟨18, by decide⟩,42), (⟨6, by decide⟩,6), (⟨1, by decide⟩,1), (⟨13, by decide⟩,23), (⟨11, by decide⟩,17), (⟨15, by decide⟩,30), (⟨9, by decide⟩,12), (⟨12, by decide⟩,20), (⟨17, by decide⟩,38), (⟨7, by decide⟩,8), (⟨16, by decide⟩,34)]⟩,
  ⟨(17/5), [(⟨21, by decide⟩,56), (⟨20, by decide⟩,51), (⟨5, by decide⟩,4), (⟨2, by decide⟩,1), (⟨14, by decide⟩,26), (⟨10, by decide⟩,14), (⟨4, by decide⟩,3), (⟨3, by decide⟩,2), (⟨18, by decide⟩,42), (⟨13, by decide⟩,23), (⟨6, by decide⟩,6), (⟨15, by decide⟩,30), (⟨11, by decide⟩,17), (⟨1, by decide⟩,1), (⟨17, by decide⟩,38), (⟨9, by decide⟩,12), (⟨12, by decide⟩,20), (⟨16, by decide⟩,34), (⟨19, by decide⟩,47), (⟨7, by decide⟩,8), (⟨8, by decide⟩,10)]⟩,
  ⟨(29/8), [(⟨5, by decide⟩,4), (⟨14, by decide⟩,26), (⟨2, by decide⟩,1), (⟨18, by decide⟩,42), (⟨10, by decide⟩,14), (⟨4, by decide⟩,3), (⟨3, by decide⟩,2), (⟨15, by decide⟩,30), (⟨13, by decide⟩,23), (⟨17, by decide⟩,38), (⟨11, by decide⟩,17), (⟨6, by decide⟩,6), (⟨16, by decide⟩,34), (⟨12, by decide⟩,20), (⟨19, by decide⟩,47), (⟨9, by decide⟩,12), (⟨1, by decide⟩,1), (⟨21, by decide⟩,57), (⟨7, by decide⟩,8), (⟨20, by decide⟩,52), (⟨8, by decide⟩,10)]⟩,
  ⟨4, [(⟨2, by decide⟩,1), (⟨15, by decide⟩,30), (⟨17, by decide⟩,38), (⟨13, by decide⟩,23), (⟨4, by decide⟩,3), (⟨19, by decide⟩,47), (⟨3, by decide⟩,2), (⟨16, by decide⟩,34), (⟨11, by decide⟩,17), (⟨12, by decide⟩,20), (⟨21, by decide⟩,57), (⟨6, by decide⟩,6), (⟨20, by decide⟩,52), (⟨9, by decide⟩,12), (⟨7, by decide⟩,8), (⟨1, by decide⟩,1), (⟨8, by decide⟩,10), (⟨14, by decide⟩,27), (⟨18, by decide⟩,43), (⟨5, by decide⟩,5), (⟨10, by decide⟩,15)]⟩,
  ⟨(56/13), [(⟨16, by decide⟩,34), (⟨2, by decide⟩,1), (⟨21, by decide⟩,57), (⟨11, by decide⟩,17), (⟨20, by decide⟩,52), (⟨4, by decide⟩,3), (⟨12, by decide⟩,20), (⟨3, by decide⟩,2), (⟨9, by decide⟩,12), (⟨6, by decide⟩,6), (⟨8, by decide⟩,10), (⟨7, by decide⟩,8), (⟨18, by decide⟩,43), (⟨14, by decide⟩,27), (⟨1, by decide⟩,1), (⟨10, by decide⟩,15), (⟨5, by decide⟩,5), (⟨17, by decide⟩,39), (⟨15, by decide⟩,31), (⟨19, by decide⟩,48), (⟨13, by decide⟩,24)]⟩,
  ⟨(14/3), [(⟨2, by decide⟩,1), (⟨4, by decide⟩,3), (⟨9, by decide⟩,12), (⟨3, by decide⟩,2), (⟨18, by decide⟩,43), (⟨6, by decide⟩,6), (⟨14, by decide⟩,27), (⟨8, by decide⟩,10), (⟨7, by decide⟩,8), (⟨17, by decide⟩,39), (⟨19, by decide⟩,48), (⟨15, by decide⟩,31), (⟨1, by decide⟩,1), (⟨10, by decide⟩,15), (⟨21, by decide⟩,58), (⟨16, by decide⟩,35), (⟨20, by decide⟩,53), (⟨13, by decide⟩,24), (⟨5, by decide⟩,5), (⟨11, by decide⟩,18), (⟨12, by decide⟩,21)]⟩,
  ⟨(59/12), [(⟨4, by decide⟩,3), (⟨14, by decide⟩,27), (⟨6, by decide⟩,6), (⟨3, by decide⟩,2), (⟨8, by decide⟩,10), (⟨19, by decide⟩,48), (⟨17, by decide⟩,39), (⟨21, by decide⟩,58), (⟨7, by decide⟩,8), (⟨15, by decide⟩,31), (⟨20, by decide⟩,53), (⟨16, by decide⟩,35), (⟨10, by decide⟩,15), (⟨13, by decide⟩,24), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨11, by decide⟩,18), (⟨12, by decide⟩,21), (⟨18, by decide⟩,44), (⟨9, by decide⟩,13), (⟨2, by decide⟩,2)]⟩,
  ⟨5, [(⟨6, by decide⟩,6), (⟨19, by decide⟩,48), (⟨21, by decide⟩,58), (⟨3, by decide⟩,2), (⟨17, by decide⟩,39), (⟨8, by decide⟩,10), (⟨20, by decide⟩,53), (⟨15, by decide⟩,31), (⟨7, by decide⟩,8), (⟨16, by decide⟩,35), (⟨10, by decide⟩,15), (⟨13, by decide⟩,24), (⟨11, by decide⟩,18), (⟨1, by decide⟩,1), (⟨12, by decide⟩,21), (⟨5, by decide⟩,5), (⟨18, by decide⟩,44), (⟨9, by decide⟩,13), (⟨14, by decide⟩,28), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4)]⟩,
  ⟨(43/8), [(⟨3, by decide⟩,2), (⟨16, by decide⟩,35), (⟨8, by decide⟩,10), (⟨7, by decide⟩,8), (⟨13, by decide⟩,24), (⟨10, by decide⟩,15), (⟨12, by decide⟩,21), (⟨18, by decide⟩,44), (⟨11, by decide⟩,18), (⟨5, by decide⟩,5), (⟨1, by decide⟩,1), (⟨14, by decide⟩,28), (⟨9, by decide⟩,13), (⟨21, by decide⟩,59), (⟨19, by decide⟩,49), (⟨17, by decide⟩,40), (⟨20, by decide⟩,54), (⟨4, by decide⟩,4), (⟨2, by decide⟩,2), (⟨6, by decide⟩,7), (⟨15, by decide⟩,32)]⟩,
  ⟨(57/10), [(⟨18, by decide⟩,44), (⟨12, by decide⟩,21), (⟨11, by decide⟩,18), (⟨21, by decide⟩,59), (⟨19, by decide⟩,49), (⟨14, by decide⟩,28), (⟨5, by decide⟩,5), (⟨20, by decide⟩,54), (⟨17, by decide⟩,40), (⟨9, by decide⟩,13), (⟨1, by decide⟩,1), (⟨15, by decide⟩,32), (⟨16, by decide⟩,36), (⟨6, by decide⟩,7), (⟨4, by decide⟩,4), (⟨8, by decide⟩,11), (⟨2, by decide⟩,2), (⟨13, by decide⟩,25), (⟨7, by decide⟩,9), (⟨3, by decide⟩,3), (⟨10, by decide⟩,16)]⟩,
  ⟨(71/12), [(⟨12, by decide⟩,21), (⟨11, by decide⟩,18), (⟨21, by decide⟩,59), (⟨19, by decide⟩,49), (⟨20, by decide⟩,54), (⟨14, by decide⟩,28), (⟨17, by decide⟩,40), (⟨5, by decide⟩,5), (⟨9, by decide⟩,13), (⟨15, by decide⟩,32), (⟨16, by decide⟩,36), (⟨1, by decide⟩,1), (⟨6, by decide⟩,7), (⟨13, by decide⟩,25), (⟨4, by decide⟩,4), (⟨8, by decide⟩,11), (⟨2, by decide⟩,2), (⟨18, by decide⟩,45), (⟨10, by decide⟩,16), (⟨7, by decide⟩,9), (⟨3, by decide⟩,3)]⟩,
  ⟨6, [(⟨14, by decide⟩,28), (⟨17, by decide⟩,40), (⟨15, by decide⟩,32), (⟨5, by decide⟩,5), (⟨16, by decide⟩,36), (⟨9, by decide⟩,13), (⟨1, by decide⟩,1), (⟨13, by decide⟩,25), (⟨18, by decide⟩,45), (⟨6, by decide⟩,7), (⟨8, by decide⟩,11), (⟨4, by decide⟩,4), (⟨10, by decide⟩,16), (⟨7, by decide⟩,9), (⟨21, by decide⟩,60), (⟨2, by decide⟩,2), (⟨12, by decide⟩,22), (⟨3, by decide⟩,3), (⟨19, by decide⟩,50), (⟨11, by decide⟩,19), (⟨20, by decide⟩,55)]⟩
]
private theorem ramsey22Paths1Part1_checked :
    ramseyCellCheck 17 2 4 6 (⟨0, by decide⟩ : Fin 22) 3
      ramsey22Paths1Part1 = true := by decide +kernel

private def ramsey22Paths1Part2 : List (RamseyCell 22) := [
  ⟨(127/20), [(⟨16, by decide⟩,36), (⟨15, by decide⟩,32), (⟨9, by decide⟩,13), (⟨5, by decide⟩,5), (⟨18, by decide⟩,45), (⟨13, by decide⟩,25), (⟨21, by decide⟩,60), (⟨1, by decide⟩,1), (⟨8, by decide⟩,11), (⟨6, by decide⟩,7), (⟨10, by decide⟩,16), (⟨19, by decide⟩,50), (⟨4, by decide⟩,4), (⟨20, by decide⟩,55), (⟨7, by decide⟩,9), (⟨12, by decide⟩,22), (⟨11, by decide⟩,19), (⟨2, by decide⟩,2), (⟨17, by decide⟩,41), (⟨14, by decide⟩,29), (⟨3, by decide⟩,3)]⟩,
  ⟨(98/15), [(⟨9, by decide⟩,13), (⟨5, by decide⟩,5), (⟨18, by decide⟩,45), (⟨13, by decide⟩,25), (⟨21, by decide⟩,60), (⟨19, by decide⟩,50), (⟨8, by decide⟩,11), (⟨1, by decide⟩,1), (⟨10, by decide⟩,16), (⟨20, by decide⟩,55), (⟨6, by decide⟩,7), (⟨12, by decide⟩,22), (⟨4, by decide⟩,4), (⟨7, by decide⟩,9), (⟨11, by decide⟩,19), (⟨17, by decide⟩,41), (⟨14, by decide⟩,29), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨16, by decide⟩,37), (⟨15, by decide⟩,33)]⟩,
  ⟨(67/10), [(⟨9, by decide⟩,13), (⟨21, by decide⟩,60), (⟨13, by decide⟩,25), (⟨5, by decide⟩,5), (⟨19, by decide⟩,50), (⟨20, by decide⟩,55), (⟨10, by decide⟩,16), (⟨8, by decide⟩,11), (⟨12, by decide⟩,22), (⟨6, by decide⟩,7), (⟨17, by decide⟩,41), (⟨1, by decide⟩,1), (⟨11, by decide⟩,19), (⟨7, by decide⟩,9), (⟨14, by decide⟩,29), (⟨4, by decide⟩,4), (⟨16, by decide⟩,37), (⟨2, by decide⟩,2), (⟨15, by decide⟩,33), (⟨3, by decide⟩,3), (⟨18, by decide⟩,46)]⟩,
  ⟨(139/20), [(⟨5, by decide⟩,5), (⟨17, by decide⟩,41), (⟨10, by decide⟩,16), (⟨12, by decide⟩,22), (⟨8, by decide⟩,11), (⟨14, by decide⟩,29), (⟨6, by decide⟩,7), (⟨11, by decide⟩,19), (⟨7, by decide⟩,9), (⟨1, by decide⟩,1), (⟨16, by decide⟩,37), (⟨4, by decide⟩,4), (⟨15, by decide⟩,33), (⟨18, by decide⟩,46), (⟨2, by decide⟩,2), (⟨21, by decide⟩,61), (⟨3, by decide⟩,3), (⟨9, by decide⟩,14), (⟨13, by decide⟩,26), (⟨19, by decide⟩,51), (⟨20, by decide⟩,56)]⟩,
  ⟨7, [(⟨5, by decide⟩,5), (⟨17, by decide⟩,41), (⟨10, by decide⟩,16), (⟨12, by decide⟩,22), (⟨8, by decide⟩,11), (⟨14, by decide⟩,29), (⟨11, by decide⟩,19), (⟨6, by decide⟩,7), (⟨7, by decide⟩,9), (⟨16, by decide⟩,37), (⟨15, by decide⟩,33), (⟨1, by decide⟩,1), (⟨4, by decide⟩,4), (⟨18, by decide⟩,46), (⟨21, by decide⟩,61), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨9, by decide⟩,14), (⟨19, by decide⟩,51), (⟨20, by decide⟩,56), (⟨13, by decide⟩,26)]⟩,
  ⟨(51/7), [(⟨12, by decide⟩,22), (⟨10, by decide⟩,16), (⟨14, by decide⟩,29), (⟨8, by decide⟩,11), (⟨11, by decide⟩,19), (⟨16, by decide⟩,37), (⟨6, by decide⟩,7), (⟨15, by decide⟩,33), (⟨7, by decide⟩,9), (⟨21, by decide⟩,61), (⟨18, by decide⟩,46), (⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨20, by decide⟩,56), (⟨19, by decide⟩,51), (⟨13, by decide⟩,26), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨9, by decide⟩,14), (⟨17, by decide⟩,42), (⟨5, by decide⟩,6)]⟩,
  ⟨(37/5), [(⟨8, by decide⟩,11), (⟨11, by decide⟩,19), (⟨15, by decide⟩,33), (⟨21, by decide⟩,61), (⟨18, by decide⟩,46), (⟨6, by decide⟩,7), (⟨7, by decide⟩,9), (⟨20, by decide⟩,56), (⟨19, by decide⟩,51), (⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,26), (⟨9, by decide⟩,14), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨17, by decide⟩,42), (⟨12, by decide⟩,23), (⟨5, by decide⟩,6), (⟨14, by decide⟩,30), (⟨10, by decide⟩,17), (⟨16, by decide⟩,38)]⟩,
  ⟨(23/3), [(⟨20, by decide⟩,56), (⟨6, by decide⟩,7), (⟨19, by decide⟩,51), (⟨7, by decide⟩,9), (⟨4, by decide⟩,4), (⟨13, by decide⟩,26), (⟨1, by decide⟩,1), (⟨17, by decide⟩,42), (⟨9, by decide⟩,14), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨14, by decide⟩,30), (⟨12, by decide⟩,23), (⟨16, by decide⟩,38), (⟨10, by decide⟩,17), (⟨21, by decide⟩,62), (⟨5, by decide⟩,6), (⟨15, by decide⟩,34), (⟨11, by decide⟩,20), (⟨18, by decide⟩,47), (⟨8, by decide⟩,12)]⟩,
  ⟨8, [(⟨7, by decide⟩,9), (⟨13, by decide⟩,26), (⟨17, by decide⟩,42), (⟨4, by decide⟩,4), (⟨9, by decide⟩,14), (⟨1, by decide⟩,1), (⟨21, by decide⟩,62), (⟨14, by decide⟩,30), (⟨16, by decide⟩,38), (⟨12, by decide⟩,23), (⟨3, by decide⟩,3), (⟨18, by decide⟩,47), (⟨2, by decide⟩,2), (⟨15, by decide⟩,34), (⟨10, by decide⟩,17), (⟨11, by decide⟩,20), (⟨20, by decide⟩,57), (⟨5, by decide⟩,6), (⟨19, by decide⟩,52), (⟨8, by decide⟩,12), (⟨6, by decide⟩,8)]⟩,
  ⟨(108/13), [(⟨21, by decide⟩,62), (⟨9, by decide⟩,14), (⟨4, by decide⟩,4), (⟨16, by decide⟩,38), (⟨14, by decide⟩,30), (⟨18, by decide⟩,47), (⟨12, by decide⟩,23), (⟨1, by decide⟩,1), (⟨15, by decide⟩,34), (⟨20, by decide⟩,57), (⟨10, by decide⟩,17), (⟨3, by decide⟩,3), (⟨19, by decide⟩,52), (⟨11, by decide⟩,20), (⟨2, by decide⟩,2), (⟨8, by decide⟩,12), (⟨5, by decide⟩,6), (⟨7, by decide⟩,10), (⟨6, by decide⟩,8), (⟨17, by decide⟩,43), (⟨13, by decide⟩,27)]⟩,
  ⟨(121/14), [(⟨9, by decide⟩,14), (⟨20, by decide⟩,57), (⟨15, by decide⟩,34), (⟨19, by decide⟩,52), (⟨12, by decide⟩,23), (⟨4, by decide⟩,4), (⟨10, by decide⟩,17), (⟨11, by decide⟩,20), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨8, by decide⟩,12), (⟨2, by decide⟩,2), (⟨17, by decide⟩,43), (⟨5, by decide⟩,6), (⟨13, by decide⟩,27), (⟨21, by decide⟩,63), (⟨7, by decide⟩,10), (⟨6, by decide⟩,8), (⟨16, by decide⟩,39), (⟨18, by decide⟩,48), (⟨14, by decide⟩,31)]⟩,
  ⟨(107/12), [(⟨4, by decide⟩,4), (⟨10, by decide⟩,17), (⟨11, by decide⟩,20), (⟨17, by decide⟩,43), (⟨21, by decide⟩,63), (⟨8, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨13, by decide⟩,27), (⟨5, by decide⟩,6), (⟨2, by decide⟩,2), (⟨7, by decide⟩,10), (⟨18, by decide⟩,48), (⟨16, by decide⟩,39), (⟨20, by decide⟩,58), (⟨6, by decide⟩,8), (⟨14, by decide⟩,31), (⟨19, by decide⟩,53), (⟨15, by decide⟩,35), (⟨9, by decide⟩,15), (⟨12, by decide⟩,24)]⟩
]
private theorem ramsey22Paths1Part2_checked :
    ramseyCellCheck 17 2 4 (107/12) (⟨0, by decide⟩ : Fin 22) 6
      ramsey22Paths1Part2 = true := by decide +kernel

private def ramsey22Paths1Part3 : List (RamseyCell 22) := [
  ⟨9, [(⟨4, by decide⟩,4), (⟨17, by decide⟩,43), (⟨21, by decide⟩,63), (⟨8, by decide⟩,12), (⟨13, by decide⟩,27), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨5, by decide⟩,6), (⟨18, by decide⟩,48), (⟨20, by decide⟩,58), (⟨2, by decide⟩,2), (⟨16, by decide⟩,39), (⟨7, by decide⟩,10), (⟨19, by decide⟩,53), (⟨14, by decide⟩,31), (⟨6, by decide⟩,8), (⟨15, by decide⟩,35), (⟨9, by decide⟩,15), (⟨12, by decide⟩,24), (⟨10, by decide⟩,18), (⟨11, by decide⟩,21)]⟩,
  ⟨(121/13), [(⟨13, by decide⟩,27), (⟨8, by decide⟩,12), (⟨20, by decide⟩,58), (⟨18, by decide⟩,48), (⟨16, by decide⟩,39), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨19, by decide⟩,53), (⟨5, by decide⟩,6), (⟨2, by decide⟩,2), (⟨14, by decide⟩,31), (⟨7, by decide⟩,10), (⟨15, by decide⟩,35), (⟨6, by decide⟩,8), (⟨12, by decide⟩,24), (⟨9, by decide⟩,15), (⟨11, by decide⟩,21), (⟨10, by decide⟩,18), (⟨21, by decide⟩,64), (⟨17, by decide⟩,44), (⟨4, by decide⟩,5)]⟩,
  ⟨(29/3), [(⟨8, by decide⟩,12), (⟨14, by decide⟩,31), (⟨15, by decide⟩,35), (⟨3, by decide⟩,3), (⟨5, by decide⟩,6), (⟨1, by decide⟩,1), (⟨7, by decide⟩,10), (⟨12, by decide⟩,24), (⟨2, by decide⟩,2), (⟨6, by decide⟩,8), (⟨21, by decide⟩,64), (⟨9, by decide⟩,15), (⟨17, by decide⟩,44), (⟨11, by decide⟩,21), (⟨10, by decide⟩,18), (⟨20, by decide⟩,59), (⟨18, by decide⟩,49), (⟨4, by decide⟩,5), (⟨13, by decide⟩,28), (⟨19, by decide⟩,54), (⟨16, by decide⟩,40)]⟩,
  ⟨(119/12), [(⟨21, by decide⟩,64), (⟨12, by decide⟩,24), (⟨5, by decide⟩,6), (⟨3, by decide⟩,3), (⟨7, by decide⟩,10), (⟨17, by decide⟩,44), (⟨1, by decide⟩,1), (⟨9, by decide⟩,15), (⟨6, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,21), (⟨20, by decide⟩,59), (⟨10, by decide⟩,18), (⟨18, by decide⟩,49), (⟨19, by decide⟩,54), (⟨13, by decide⟩,28), (⟨16, by decide⟩,40), (⟨4, by decide⟩,5), (⟨8, by decide⟩,13), (⟨14, by decide⟩,32), (⟨15, by decide⟩,36)]⟩,
  ⟨10, [(⟨12, by decide⟩,24), (⟨17, by decide⟩,44), (⟨5, by decide⟩,6), (⟨7, by decide⟩,10), (⟨3, by decide⟩,3), (⟨9, by decide⟩,15), (⟨6, by decide⟩,8), (⟨20, by decide⟩,59), (⟨1, by decide⟩,1), (⟨11, by decide⟩,21), (⟨2, by decide⟩,2), (⟨18, by decide⟩,49), (⟨10, by decide⟩,18), (⟨19, by decide⟩,54), (⟨13, by decide⟩,28), (⟨16, by decide⟩,40), (⟨14, by decide⟩,32), (⟨4, by decide⟩,5), (⟨15, by decide⟩,36), (⟨8, by decide⟩,13), (⟨21, by decide⟩,65)]⟩,
  ⟨(207/20), [(⟨7, by decide⟩,10), (⟨5, by decide⟩,6), (⟨9, by decide⟩,15), (⟨18, by decide⟩,49), (⟨3, by decide⟩,3), (⟨6, by decide⟩,8), (⟨19, by decide⟩,54), (⟨11, by decide⟩,21), (⟨10, by decide⟩,18), (⟨1, by decide⟩,1), (⟨16, by decide⟩,40), (⟨2, by decide⟩,2), (⟨13, by decide⟩,28), (⟨15, by decide⟩,36), (⟨21, by decide⟩,65), (⟨14, by decide⟩,32), (⟨8, by decide⟩,13), (⟨4, by decide⟩,5), (⟨17, by decide⟩,45), (⟨12, by decide⟩,25), (⟨20, by decide⟩,60)]⟩,
  ⟨(53/5), [(⟨11, by decide⟩,21), (⟨16, by decide⟩,40), (⟨6, by decide⟩,8), (⟨10, by decide⟩,18), (⟨3, by decide⟩,3), (⟨13, by decide⟩,28), (⟨21, by decide⟩,65), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨15, by decide⟩,36), (⟨14, by decide⟩,32), (⟨17, by decide⟩,45), (⟨8, by decide⟩,13), (⟨20, by decide⟩,60), (⟨4, by decide⟩,5), (⟨12, by decide⟩,25), (⟨18, by decide⟩,50), (⟨19, by decide⟩,55), (⟨7, by decide⟩,11), (⟨9, by decide⟩,16), (⟨5, by decide⟩,7)]⟩,
  ⟨(141/13), [(⟨3, by decide⟩,3), (⟨15, by decide⟩,36), (⟨14, by decide⟩,32), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨17, by decide⟩,45), (⟨20, by decide⟩,60), (⟨8, by decide⟩,13), (⟨12, by decide⟩,25), (⟨18, by decide⟩,50), (⟨19, by decide⟩,55), (⟨4, by decide⟩,5), (⟨9, by decide⟩,16), (⟨16, by decide⟩,41), (⟨7, by decide⟩,11), (⟨11, by decide⟩,22), (⟨5, by decide⟩,7), (⟨21, by decide⟩,66), (⟨13, by decide⟩,29), (⟨10, by decide⟩,19), (⟨6, by decide⟩,9)]⟩,
  ⟨11, [(⟨3, by decide⟩,3), (⟨17, by decide⟩,45), (⟨20, by decide⟩,60), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨8, by decide⟩,13), (⟨18, by decide⟩,50), (⟨19, by decide⟩,55), (⟨12, by decide⟩,25), (⟨4, by decide⟩,5), (⟨16, by decide⟩,41), (⟨21, by decide⟩,66), (⟨9, by decide⟩,16), (⟨11, by decide⟩,22), (⟨7, by decide⟩,11), (⟨13, by decide⟩,29), (⟨10, by decide⟩,19), (⟨5, by decide⟩,7), (⟨6, by decide⟩,9), (⟨15, by decide⟩,37), (⟨14, by decide⟩,33)]⟩,
  ⟨(79/7), [(⟨19, by decide⟩,55), (⟨18, by decide⟩,50), (⟨12, by decide⟩,25), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,13), (⟨21, by decide⟩,66), (⟨16, by decide⟩,41), (⟨4, by decide⟩,5), (⟨11, by decide⟩,22), (⟨9, by decide⟩,16), (⟨13, by decide⟩,29), (⟨7, by decide⟩,11), (⟨10, by decide⟩,19), (⟨15, by decide⟩,37), (⟨5, by decide⟩,7), (⟨14, by decide⟩,33), (⟨6, by decide⟩,9), (⟨20, by decide⟩,61), (⟨17, by decide⟩,46), (⟨3, by decide⟩,4)]⟩,
  ⟨(57/5), [(⟨12, by decide⟩,25), (⟨8, by decide⟩,13), (⟨21, by decide⟩,66), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,41), (⟨11, by decide⟩,22), (⟨4, by decide⟩,5), (⟨13, by decide⟩,29), (⟨9, by decide⟩,16), (⟨15, by decide⟩,37), (⟨7, by decide⟩,11), (⟨10, by decide⟩,19), (⟨14, by decide⟩,33), (⟨20, by decide⟩,61), (⟨17, by decide⟩,46), (⟨5, by decide⟩,7), (⟨6, by decide⟩,9), (⟨19, by decide⟩,56), (⟨18, by decide⟩,51), (⟨3, by decide⟩,4)]⟩,
  ⟨(173/15), [(⟨8, by decide⟩,13), (⟨16, by decide⟩,41), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨11, by decide⟩,22), (⟨13, by decide⟩,29), (⟨9, by decide⟩,16), (⟨4, by decide⟩,5), (⟨15, by decide⟩,37), (⟨20, by decide⟩,61), (⟨10, by decide⟩,19), (⟨14, by decide⟩,33), (⟨7, by decide⟩,11), (⟨17, by decide⟩,46), (⟨5, by decide⟩,7), (⟨6, by decide⟩,9), (⟨19, by decide⟩,56), (⟨18, by decide⟩,51), (⟨3, by decide⟩,4), (⟨12, by decide⟩,26), (⟨21, by decide⟩,67)]⟩
]
private theorem ramsey22Paths1Part3_checked :
    ramseyCellCheck 17 2 4 (173/15) (⟨0, by decide⟩ : Fin 22) (107/12)
      ramsey22Paths1Part3 = true := by decide +kernel

private def ramsey22Paths1Part4 : List (RamseyCell 22) := [
  ⟨(154/13), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨13, by decide⟩,29), (⟨11, by decide⟩,22), (⟨20, by decide⟩,61), (⟨15, by decide⟩,37), (⟨9, by decide⟩,16), (⟨14, by decide⟩,33), (⟨17, by decide⟩,46), (⟨4, by decide⟩,5), (⟨10, by decide⟩,19), (⟨7, by decide⟩,11), (⟨19, by decide⟩,56), (⟨18, by decide⟩,51), (⟨5, by decide⟩,7), (⟨6, by decide⟩,9), (⟨21, by decide⟩,67), (⟨12, by decide⟩,26), (⟨3, by decide⟩,4), (⟨16, by decide⟩,42), (⟨8, by decide⟩,14)]⟩,
  ⟨12, [(⟨20, by decide⟩,61), (⟨13, by decide⟩,29), (⟨2, by decide⟩,2), (⟨15, by decide⟩,37), (⟨11, by decide⟩,22), (⟨1, by decide⟩,1), (⟨17, by decide⟩,46), (⟨9, by decide⟩,16), (⟨14, by decide⟩,33), (⟨10, by decide⟩,19), (⟨4, by decide⟩,5), (⟨19, by decide⟩,56), (⟨7, by decide⟩,11), (⟨18, by decide⟩,51), (⟨21, by decide⟩,67), (⟨5, by decide⟩,7), (⟨6, by decide⟩,9), (⟨12, by decide⟩,26), (⟨16, by decide⟩,42), (⟨3, by decide⟩,4), (⟨8, by decide⟩,14)]⟩,
  ⟨(86/7), [(⟨14, by decide⟩,33), (⟨19, by decide⟩,56), (⟨9, by decide⟩,16), (⟨2, by decide⟩,2), (⟨18, by decide⟩,51), (⟨10, by decide⟩,19), (⟨1, by decide⟩,1), (⟨21, by decide⟩,67), (⟨7, by decide⟩,11), (⟨4, by decide⟩,5), (⟨6, by decide⟩,9), (⟨5, by decide⟩,7), (⟨16, by decide⟩,42), (⟨12, by decide⟩,26), (⟨20, by decide⟩,62), (⟨8, by decide⟩,14), (⟨3, by decide⟩,4), (⟨15, by decide⟩,38), (⟨13, by decide⟩,30), (⟨17, by decide⟩,47), (⟨11, by decide⟩,23)]⟩,
  ⟨(62/5), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨7, by decide⟩,11), (⟨4, by decide⟩,5), (⟨16, by decide⟩,42), (⟨12, by decide⟩,26), (⟨6, by decide⟩,9), (⟨5, by decide⟩,7), (⟨20, by decide⟩,62), (⟨15, by decide⟩,38), (⟨8, by decide⟩,14), (⟨17, by decide⟩,47), (⟨13, by decide⟩,30), (⟨3, by decide⟩,4), (⟨19, by decide⟩,57), (⟨11, by decide⟩,23), (⟨14, by decide⟩,34), (⟨18, by decide⟩,52), (⟨21, by decide⟩,68), (⟨9, by decide⟩,17), (⟨10, by decide⟩,20)]⟩,
  ⟨(127/10), [(⟨2, by decide⟩,2), (⟨7, by decide⟩,11), (⟨16, by decide⟩,42), (⟨1, by decide⟩,1), (⟨4, by decide⟩,5), (⟨20, by decide⟩,62), (⟨12, by decide⟩,26), (⟨6, by decide⟩,9), (⟨5, by decide⟩,7), (⟨17, by decide⟩,47), (⟨15, by decide⟩,38), (⟨19, by decide⟩,57), (⟨13, by decide⟩,30), (⟨8, by decide⟩,14), (⟨18, by decide⟩,52), (⟨14, by decide⟩,34), (⟨21, by decide⟩,68), (⟨11, by decide⟩,23), (⟨3, by decide⟩,4), (⟨9, by decide⟩,17), (⟨10, by decide⟩,20)]⟩,
  ⟨13, [(⟨2, by decide⟩,2), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨17, by decide⟩,47), (⟨19, by decide⟩,57), (⟨15, by decide⟩,38), (⟨6, by decide⟩,9), (⟨21, by decide⟩,68), (⟨5, by decide⟩,7), (⟨18, by decide⟩,52), (⟨13, by decide⟩,30), (⟨14, by decide⟩,34), (⟨8, by decide⟩,14), (⟨11, by decide⟩,23), (⟨9, by decide⟩,17), (⟨3, by decide⟩,4), (⟨10, by decide⟩,20), (⟨16, by decide⟩,43), (⟨20, by decide⟩,63), (⟨7, by decide⟩,12), (⟨12, by decide⟩,27)]⟩,
  ⟨(173/13), [(⟨18, by decide⟩,52), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨13, by decide⟩,30), (⟨6, by decide⟩,9), (⟨14, by decide⟩,34), (⟨5, by decide⟩,7), (⟨11, by decide⟩,23), (⟨8, by decide⟩,14), (⟨10, by decide⟩,20), (⟨9, by decide⟩,17), (⟨20, by decide⟩,63), (⟨16, by decide⟩,43), (⟨3, by decide⟩,4), (⟨12, by decide⟩,27), (⟨7, by decide⟩,12), (⟨19, by decide⟩,58), (⟨17, by decide⟩,48), (⟨21, by decide⟩,69), (⟨15, by decide⟩,39), (⟨2, by decide⟩,3)]⟩,
  ⟨(41/3), [(⟨6, by decide⟩,9), (⟨11, by decide⟩,23), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨20, by decide⟩,63), (⟨8, by decide⟩,14), (⟨16, by decide⟩,43), (⟨10, by decide⟩,20), (⟨9, by decide⟩,17), (⟨19, by decide⟩,58), (⟨21, by decide⟩,69), (⟨17, by decide⟩,48), (⟨3, by decide⟩,4), (⟨12, by decide⟩,27), (⟨18, by decide⟩,53), (⟨15, by decide⟩,39), (⟨7, by decide⟩,12), (⟨13, by decide⟩,31), (⟨14, by decide⟩,35), (⟨2, by decide⟩,3), (⟨4, by decide⟩,6)]⟩,
  ⟨(167/12), [(⟨8, by decide⟩,14), (⟨5, by decide⟩,7), (⟨1, by decide⟩,1), (⟨10, by decide⟩,20), (⟨21, by decide⟩,69), (⟨19, by decide⟩,58), (⟨9, by decide⟩,17), (⟨17, by decide⟩,48), (⟨18, by decide⟩,53), (⟨12, by decide⟩,27), (⟨15, by decide⟩,39), (⟨3, by decide⟩,4), (⟨7, by decide⟩,12), (⟨13, by decide⟩,31), (⟨14, by decide⟩,35), (⟨20, by decide⟩,64), (⟨11, by decide⟩,24), (⟨4, by decide⟩,6), (⟨2, by decide⟩,3), (⟨6, by decide⟩,10), (⟨16, by decide⟩,44)]⟩,
  ⟨14, [(⟨10, by decide⟩,20), (⟨1, by decide⟩,1), (⟨17, by decide⟩,48), (⟨9, by decide⟩,17), (⟨18, by decide⟩,53), (⟨12, by decide⟩,27), (⟨15, by decide⟩,39), (⟨13, by decide⟩,31), (⟨3, by decide⟩,4), (⟨14, by decide⟩,35), (⟨7, by decide⟩,12), (⟨20, by decide⟩,64), (⟨11, by decide⟩,24), (⟨16, by decide⟩,44), (⟨4, by decide⟩,6), (⟨6, by decide⟩,10), (⟨2, by decide⟩,3), (⟨8, by decide⟩,15), (⟨21, by decide⟩,70), (⟨5, by decide⟩,8), (⟨19, by decide⟩,59)]⟩,
  ⟨(187/13), [(⟨15, by decide⟩,39), (⟨1, by decide⟩,1), (⟨12, by decide⟩,27), (⟨14, by decide⟩,35), (⟨20, by decide⟩,64), (⟨13, by decide⟩,31), (⟨7, by decide⟩,12), (⟨3, by decide⟩,4), (⟨16, by decide⟩,44), (⟨11, by decide⟩,24), (⟨21, by decide⟩,70), (⟨19, by decide⟩,59), (⟨6, by decide⟩,10), (⟨4, by decide⟩,6), (⟨8, by decide⟩,15), (⟨17, by decide⟩,49), (⟨2, by decide⟩,3), (⟨5, by decide⟩,8), (⟨18, by decide⟩,54), (⟨10, by decide⟩,21), (⟨9, by decide⟩,18)]⟩,
  ⟨(73/5), [(⟨1, by decide⟩,1), (⟨14, by decide⟩,35), (⟨13, by decide⟩,31), (⟨21, by decide⟩,70), (⟨7, by decide⟩,12), (⟨16, by decide⟩,44), (⟨3, by decide⟩,4), (⟨19, by decide⟩,59), (⟨11, by decide⟩,24), (⟨17, by decide⟩,49), (⟨18, by decide⟩,54), (⟨6, by decide⟩,10), (⟨8, by decide⟩,15), (⟨4, by decide⟩,6), (⟨10, by decide⟩,21), (⟨15, by decide⟩,40), (⟨5, by decide⟩,8), (⟨9, by decide⟩,18), (⟨2, by decide⟩,3), (⟨12, by decide⟩,28), (⟨20, by decide⟩,65)]⟩
]
private theorem ramsey22Paths1Part4_checked :
    ramseyCellCheck 17 2 4 (73/5) (⟨0, by decide⟩ : Fin 22) (173/15)
      ramsey22Paths1Part4 = true := by decide +kernel

private def ramsey22Paths1Part5 : List (RamseyCell 22) := [
  ⟨(104/7), [(⟨1, by decide⟩,1), (⟨16, by decide⟩,44), (⟨19, by decide⟩,59), (⟨7, by decide⟩,12), (⟨11, by decide⟩,24), (⟨17, by decide⟩,49), (⟨18, by decide⟩,54), (⟨3, by decide⟩,4), (⟨8, by decide⟩,15), (⟨15, by decide⟩,40), (⟨6, by decide⟩,10), (⟨10, by decide⟩,21), (⟨4, by decide⟩,6), (⟨20, by decide⟩,65), (⟨12, by decide⟩,28), (⟨9, by decide⟩,18), (⟨5, by decide⟩,8), (⟨2, by decide⟩,3), (⟨14, by decide⟩,36), (⟨13, by decide⟩,32), (⟨21, by decide⟩,71)]⟩,
  ⟨15, [(⟨1, by decide⟩,1), (⟨7, by decide⟩,12), (⟨17, by decide⟩,49), (⟨18, by decide⟩,54), (⟨11, by decide⟩,24), (⟨3, by decide⟩,4), (⟨15, by decide⟩,40), (⟨20, by decide⟩,65), (⟨8, by decide⟩,15), (⟨10, by decide⟩,21), (⟨6, by decide⟩,10), (⟨12, by decide⟩,28), (⟨9, by decide⟩,18), (⟨4, by decide⟩,6), (⟨5, by decide⟩,8), (⟨14, by decide⟩,36), (⟨13, by decide⟩,32), (⟨21, by decide⟩,71), (⟨2, by decide⟩,3), (⟨16, by decide⟩,45), (⟨19, by decide⟩,60)]⟩,
  ⟨(107/7), [(⟨7, by decide⟩,12), (⟨20, by decide⟩,65), (⟨15, by decide⟩,40), (⟨3, by decide⟩,4), (⟨10, by decide⟩,21), (⟨8, by decide⟩,15), (⟨12, by decide⟩,28), (⟨6, by decide⟩,10), (⟨21, by decide⟩,71), (⟨9, by decide⟩,18), (⟨14, by decide⟩,36), (⟨4, by decide⟩,6), (⟨13, by decide⟩,32), (⟨5, by decide⟩,8), (⟨19, by decide⟩,60), (⟨16, by decide⟩,45), (⟨2, by decide⟩,3), (⟨18, by decide⟩,55), (⟨17, by decide⟩,50), (⟨11, by decide⟩,25), (⟨1, by decide⟩,2)]⟩,
  ⟨(233/15), [(⟨15, by decide⟩,40), (⟨21, by decide⟩,71), (⟨10, by decide⟩,21), (⟨3, by decide⟩,4), (⟨12, by decide⟩,28), (⟨8, by decide⟩,15), (⟨14, by decide⟩,36), (⟨6, by decide⟩,10), (⟨9, by decide⟩,18), (⟨13, by decide⟩,32), (⟨19, by decide⟩,60), (⟨16, by decide⟩,45), (⟨4, by decide⟩,6), (⟨5, by decide⟩,8), (⟨18, by decide⟩,55), (⟨17, by decide⟩,50), (⟨2, by decide⟩,3), (⟨11, by decide⟩,25), (⟨20, by decide⟩,66), (⟨7, by decide⟩,13), (⟨1, by decide⟩,2)]⟩,
  ⟨(95/6), [(⟨10, by decide⟩,21), (⟨14, by decide⟩,36), (⟨8, by decide⟩,15), (⟨16, by decide⟩,45), (⟨13, by decide⟩,32), (⟨9, by decide⟩,18), (⟨3, by decide⟩,4), (⟨6, by decide⟩,10), (⟨18, by decide⟩,55), (⟨17, by decide⟩,50), (⟨4, by decide⟩,6), (⟨5, by decide⟩,8), (⟨20, by decide⟩,66), (⟨11, by decide⟩,25), (⟨2, by decide⟩,3), (⟨15, by decide⟩,41), (⟨21, by decide⟩,72), (⟨7, by decide⟩,13), (⟨1, by decide⟩,2), (⟨12, by decide⟩,29), (⟨19, by decide⟩,61)]⟩,
  ⟨16, [(⟨8, by decide⟩,15), (⟨9, by decide⟩,18), (⟨18, by decide⟩,55), (⟨3, by decide⟩,4), (⟨17, by decide⟩,50), (⟨6, by decide⟩,10), (⟨20, by decide⟩,66), (⟨4, by decide⟩,6), (⟨5, by decide⟩,8), (⟨11, by decide⟩,25), (⟨21, by decide⟩,72), (⟨15, by decide⟩,41), (⟨2, by decide⟩,3), (⟨7, by decide⟩,13), (⟨19, by decide⟩,61), (⟨12, by decide⟩,29), (⟨14, by decide⟩,37), (⟨10, by decide⟩,22), (⟨1, by decide⟩,2), (⟨16, by decide⟩,46), (⟨13, by decide⟩,33)]⟩,
  ⟨(163/10), [(⟨6, by decide⟩,10), (⟨3, by decide⟩,4), (⟨21, by decide⟩,72), (⟨15, by decide⟩,41), (⟨5, by decide⟩,8), (⟨4, by decide⟩,6), (⟨11, by decide⟩,25), (⟨19, by decide⟩,61), (⟨7, by decide⟩,13), (⟨2, by decide⟩,3), (⟨14, by decide⟩,37), (⟨12, by decide⟩,29), (⟨16, by decide⟩,46), (⟨10, by decide⟩,22), (⟨13, by decide⟩,33), (⟨18, by decide⟩,56), (⟨8, by decide⟩,16), (⟨17, by decide⟩,51), (⟨1, by decide⟩,2), (⟨9, by decide⟩,19), (⟨20, by decide⟩,67)]⟩,
  ⟨(331/20), [(⟨3, by decide⟩,4), (⟨11, by decide⟩,25), (⟨19, by decide⟩,61), (⟨5, by decide⟩,8), (⟨4, by decide⟩,6), (⟨14, by decide⟩,37), (⟨16, by decide⟩,46), (⟨12, by decide⟩,29), (⟨18, by decide⟩,56), (⟨7, by decide⟩,13), (⟨13, by decide⟩,33), (⟨17, by decide⟩,51), (⟨10, by decide⟩,22), (⟨20, by decide⟩,67), (⟨2, by decide⟩,3), (⟨8, by decide⟩,16), (⟨9, by decide⟩,19), (⟨21, by decide⟩,73), (⟨1, by decide⟩,2), (⟨6, by decide⟩,11), (⟨15, by decide⟩,42)]⟩,
  ⟨(320/19), [(⟨3, by decide⟩,4), (⟨5, by decide⟩,8), (⟨4, by decide⟩,6), (⟨16, by decide⟩,46), (⟨14, by decide⟩,37), (⟨18, by decide⟩,56), (⟨12, by decide⟩,29), (⟨17, by decide⟩,51), (⟨20, by decide⟩,67), (⟨7, by decide⟩,13), (⟨13, by decide⟩,33), (⟨10, by decide⟩,22), (⟨21, by decide⟩,73), (⟨2, by decide⟩,3), (⟨8, by decide⟩,16), (⟨9, by decide⟩,19), (⟨15, by decide⟩,42), (⟨6, by decide⟩,11), (⟨1, by decide⟩,2), (⟨19, by decide⟩,62), (⟨11, by decide⟩,26)]⟩,
  ⟨17, [(⟨16, by decide⟩,46), (⟨18, by decide⟩,56), (⟨14, by decide⟩,37), (⟨5, by decide⟩,8), (⟨20, by decide⟩,67), (⟨4, by decide⟩,6), (⟨17, by decide⟩,51), (⟨12, by decide⟩,29), (⟨13, by decide⟩,33), (⟨7, by decide⟩,13), (⟨21, by decide⟩,73), (⟨10, by decide⟩,22), (⟨8, by decide⟩,16), (⟨2, by decide⟩,3), (⟨9, by decide⟩,19), (⟨15, by decide⟩,42), (⟨19, by decide⟩,62), (⟨6, by decide⟩,11), (⟨11, by decide⟩,26), (⟨1, by decide⟩,2), (⟨3, by decide⟩,5)]⟩
]
private theorem ramsey22Paths1Part5_checked :
    ramseyCellCheck 17 2 4 17 (⟨0, by decide⟩ : Fin 22) (73/5)
      ramsey22Paths1Part5 = true := by decide +kernel

private def ramsey22Join1Part0 := ramsey22Paths1Part0 ++ ramsey22Paths1Part1
private theorem ramsey22Join1Part0_checked :
    ramseyCellCheck 17 2 4 6 (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join1Part0 = true := ramseyCellCheck_append ramsey22Paths1Part0_checked ramsey22Paths1Part1_checked

private def ramsey22Join1Part1 := ramsey22Paths1Part2 ++ ramsey22Paths1Part3
private theorem ramsey22Join1Part1_checked :
    ramseyCellCheck 17 2 4 (173/15) (⟨0, by decide⟩ : Fin 22) 6
      ramsey22Join1Part1 = true := ramseyCellCheck_append ramsey22Paths1Part2_checked ramsey22Paths1Part3_checked

private def ramsey22Join1Part2 := ramsey22Paths1Part4 ++ ramsey22Paths1Part5
private theorem ramsey22Join1Part2_checked :
    ramseyCellCheck 17 2 4 17 (⟨0, by decide⟩ : Fin 22) (173/15)
      ramsey22Join1Part2 = true := ramseyCellCheck_append ramsey22Paths1Part4_checked ramsey22Paths1Part5_checked

private def ramsey22Join1Part3 := ramsey22Join1Part0 ++ ramsey22Join1Part1
private theorem ramsey22Join1Part3_checked :
    ramseyCellCheck 17 2 4 (173/15) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join1Part3 = true := ramseyCellCheck_append ramsey22Join1Part0_checked ramsey22Join1Part1_checked

private def ramsey22Join1Part4 := ramsey22Join1Part3 ++ ramsey22Join1Part2
private theorem ramsey22Join1Part4_checked :
    ramseyCellCheck 17 2 4 17 (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join1Part4 = true := ramseyCellCheck_append ramsey22Join1Part3_checked ramsey22Join1Part2_checked

private theorem ramsey22Row1 : ramseyMaxGap 17 22 2 = 4 := by
  apply le_antisymm
  · have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramsey22Join1Part4_checked
    have h := ramseyBound_of_numericCover 17 2 4 22 (by norm_num)
      (by decide) (by norm_num) hcover
    norm_num at h
    exact h
  · apply ramsey22Witness (p := 17) (q := 2) (beta := 17)
      (left := 4) (right := 8) <;> try norm_num
    intro k
    fin_cases k
    · exact ⟨0, by norm_num [ramseyLiftValue]⟩
    · exact ⟨2, by norm_num [ramseyLiftValue]⟩
    · exact ⟨3, by norm_num [ramseyLiftValue]⟩
    · exact ⟨5, by norm_num [ramseyLiftValue]⟩
    · exact ⟨6, by norm_num [ramseyLiftValue]⟩
    · exact ⟨8, by norm_num [ramseyLiftValue]⟩
    · exact ⟨11, by norm_num [ramseyLiftValue]⟩
    · exact ⟨13, by norm_num [ramseyLiftValue]⟩
    · exact ⟨16, by norm_num [ramseyLiftValue]⟩
    · exact ⟨19, by norm_num [ramseyLiftValue]⟩
    · exact ⟨22, by norm_num [ramseyLiftValue]⟩
    · exact ⟨26, by norm_num [ramseyLiftValue]⟩
    · exact ⟨29, by norm_num [ramseyLiftValue]⟩
    · exact ⟨33, by norm_num [ramseyLiftValue]⟩
    · exact ⟨38, by norm_num [ramseyLiftValue]⟩
    · exact ⟨42, by norm_num [ramseyLiftValue]⟩
    · exact ⟨47, by norm_num [ramseyLiftValue]⟩
    · exact ⟨51, by norm_num [ramseyLiftValue]⟩
    · exact ⟨57, by norm_num [ramseyLiftValue]⟩
    · exact ⟨62, by norm_num [ramseyLiftValue]⟩
    · exact ⟨68, by norm_num [ramseyLiftValue]⟩
    · exact ⟨73, by norm_num [ramseyLiftValue]⟩

private def ramsey22Paths2Part0 : List (RamseyCell 22) := [
  ⟨(7/26), [(⟨8, by decide⟩,2), (⟨20, by decide⟩,12), (⟨14, by decide⟩,6), (⟨5, by decide⟩,1), (⟨19, by decide⟩,11), (⟨15, by decide⟩,7), (⟨18, by decide⟩,10), (⟨16, by decide⟩,8), (⟨11, by decide⟩,4), (⟨17, by decide⟩,9), (⟨4, by decide⟩,1), (⟨7, by decide⟩,2), (⟨9, by decide⟩,3), (⟨12, by decide⟩,5), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨21, by decide⟩,14), (⟨6, by decide⟩,2), (⟨13, by decide⟩,6), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4)]⟩,
  ⟨(1/2), [(⟨19, by decide⟩,11), (⟨15, by decide⟩,7), (⟨18, by decide⟩,10), (⟨5, by decide⟩,1), (⟨16, by decide⟩,8), (⟨17, by decide⟩,9), (⟨11, by decide⟩,4), (⟨7, by decide⟩,2), (⟨9, by decide⟩,3), (⟨4, by decide⟩,1), (⟨12, by decide⟩,5), (⟨21, by decide⟩,14), (⟨3, by decide⟩,1), (⟨13, by decide⟩,6), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨20, by decide⟩,13), (⟨10, by decide⟩,4), (⟨1, by decide⟩,1), (⟨8, by decide⟩,3), (⟨14, by decide⟩,7)]⟩,
  ⟨(5/6), [(⟨11, by decide⟩,4), (⟨5, by decide⟩,1), (⟨9, by decide⟩,3), (⟨7, by decide⟩,2), (⟨21, by decide⟩,14), (⟨12, by decide⟩,5), (⟨4, by decide⟩,1), (⟨20, by decide⟩,13), (⟨13, by decide⟩,6), (⟨3, by decide⟩,1), (⟨10, by decide⟩,4), (⟨6, by decide⟩,2), (⟨19, by decide⟩,12), (⟨14, by decide⟩,7), (⟨2, by decide⟩,1), (⟨8, by decide⟩,3), (⟨18, by decide⟩,11), (⟨15, by decide⟩,8), (⟨17, by decide⟩,10), (⟨16, by decide⟩,9), (⟨1, by decide⟩,1)]⟩,
  ⟨(11/10), [(⟨12, by decide⟩,5), (⟨9, by decide⟩,3), (⟨20, by decide⟩,13), (⟨7, by decide⟩,2), (⟨4, by decide⟩,1), (⟨13, by decide⟩,6), (⟨19, by decide⟩,12), (⟨14, by decide⟩,7), (⟨18, by decide⟩,11), (⟨10, by decide⟩,4), (⟨3, by decide⟩,1), (⟨15, by decide⟩,8), (⟨17, by decide⟩,10), (⟨16, by decide⟩,9), (⟨6, by decide⟩,2), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨11, by decide⟩,5), (⟨21, by decide⟩,15), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2)]⟩,
  ⟨(13/9), [(⟨19, by decide⟩,12), (⟨7, by decide⟩,2), (⟨13, by decide⟩,6), (⟨18, by decide⟩,11), (⟨14, by decide⟩,7), (⟨4, by decide⟩,1), (⟨17, by decide⟩,10), (⟨15, by decide⟩,8), (⟨16, by decide⟩,9), (⟨10, by decide⟩,4), (⟨6, by decide⟩,2), (⟨21, by decide⟩,15), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨11, by decide⟩,5), (⟨2, by decide⟩,1), (⟨20, by decide⟩,14), (⟨12, by decide⟩,6), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨9, by decide⟩,4)]⟩,
  ⟨(3/2), [(⟨7, by decide⟩,2), (⟨13, by decide⟩,6), (⟨18, by decide⟩,11), (⟨14, by decide⟩,7), (⟨17, by decide⟩,10), (⟨4, by decide⟩,1), (⟨15, by decide⟩,8), (⟨16, by decide⟩,9), (⟨10, by decide⟩,4), (⟨21, by decide⟩,15), (⟨6, by decide⟩,2), (⟨8, by decide⟩,3), (⟨3, by decide⟩,1), (⟨11, by decide⟩,5), (⟨20, by decide⟩,14), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,13), (⟨9, by decide⟩,4)]⟩,
  ⟨(11/6), [(⟨21, by decide⟩,15), (⟨10, by decide⟩,4), (⟨4, by decide⟩,1), (⟨8, by decide⟩,3), (⟨6, by decide⟩,2), (⟨20, by decide⟩,14), (⟨11, by decide⟩,5), (⟨3, by decide⟩,1), (⟨19, by decide⟩,13), (⟨12, by decide⟩,6), (⟨2, by decide⟩,1), (⟨9, by decide⟩,4), (⟨5, by decide⟩,2), (⟨18, by decide⟩,12), (⟨13, by decide⟩,7), (⟨1, by decide⟩,1), (⟨7, by decide⟩,3), (⟨17, by decide⟩,11), (⟨14, by decide⟩,8), (⟨16, by decide⟩,10), (⟨15, by decide⟩,9)]⟩,
  ⟨(21/10), [(⟨4, by decide⟩,1), (⟨11, by decide⟩,5), (⟨8, by decide⟩,3), (⟨19, by decide⟩,13), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,6), (⟨18, by decide⟩,12), (⟨13, by decide⟩,7), (⟨17, by decide⟩,11), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨14, by decide⟩,8), (⟨21, by decide⟩,16), (⟨16, by decide⟩,10), (⟨15, by decide⟩,9), (⟨5, by decide⟩,2), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨10, by decide⟩,5), (⟨20, by decide⟩,15)]⟩,
  ⟨(22/9), [(⟨4, by decide⟩,1), (⟨8, by decide⟩,3), (⟨18, by decide⟩,12), (⟨6, by decide⟩,2), (⟨12, by decide⟩,6), (⟨17, by decide⟩,11), (⟨21, by decide⟩,16), (⟨13, by decide⟩,7), (⟨3, by decide⟩,1), (⟨16, by decide⟩,10), (⟨14, by decide⟩,8), (⟨15, by decide⟩,9), (⟨9, by decide⟩,4), (⟨5, by decide⟩,2), (⟨20, by decide⟩,15), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨10, by decide⟩,5), (⟨1, by decide⟩,1), (⟨19, by decide⟩,14), (⟨11, by decide⟩,6)]⟩,
  ⟨(5/2), [(⟨4, by decide⟩,1), (⟨8, by decide⟩,3), (⟨18, by decide⟩,12), (⟨6, by decide⟩,2), (⟨12, by decide⟩,6), (⟨17, by decide⟩,11), (⟨21, by decide⟩,16), (⟨13, by decide⟩,7), (⟨3, by decide⟩,1), (⟨16, by decide⟩,10), (⟨14, by decide⟩,8), (⟨15, by decide⟩,9), (⟨9, by decide⟩,4), (⟨20, by decide⟩,15), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨10, by decide⟩,5), (⟨1, by decide⟩,1), (⟨19, by decide⟩,14), (⟨11, by decide⟩,6)]⟩,
  ⟨(73/26), [(⟨6, by decide⟩,2), (⟨16, by decide⟩,10), (⟨13, by decide⟩,7), (⟨15, by decide⟩,9), (⟨14, by decide⟩,8), (⟨20, by decide⟩,15), (⟨9, by decide⟩,4), (⟨3, by decide⟩,1), (⟨7, by decide⟩,3), (⟨5, by decide⟩,2), (⟨19, by decide⟩,14), (⟨10, by decide⟩,5), (⟨2, by decide⟩,1), (⟨18, by decide⟩,13), (⟨11, by decide⟩,6), (⟨1, by decide⟩,1), (⟨21, by decide⟩,17), (⟨8, by decide⟩,4), (⟨4, by decide⟩,2), (⟨17, by decide⟩,12), (⟨12, by decide⟩,7)]⟩,
  ⟨(49/16), [(⟨9, by decide⟩,4), (⟨19, by decide⟩,14), (⟨3, by decide⟩,1), (⟨10, by decide⟩,5), (⟨7, by decide⟩,3), (⟨18, by decide⟩,13), (⟨21, by decide⟩,17), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,6), (⟨17, by decide⟩,12), (⟨12, by decide⟩,7), (⟨16, by decide⟩,11), (⟨8, by decide⟩,4), (⟨20, by decide⟩,16), (⟨13, by decide⟩,8), (⟨15, by decide⟩,10), (⟨1, by decide⟩,1), (⟨14, by decide⟩,9), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3)]⟩
]
private theorem ramsey22Paths2Part0_checked :
    ramseyCellCheck 17 (1/2) 4 (49/16) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Paths2Part0 = true := by decide +kernel

private def ramsey22Paths2Part1 : List (RamseyCell 22) := [
  ⟨(85/26), [(⟨3, by decide⟩,1), (⟨18, by decide⟩,13), (⟨21, by decide⟩,17), (⟨10, by decide⟩,5), (⟨7, by decide⟩,3), (⟨5, by decide⟩,2), (⟨17, by decide⟩,12), (⟨11, by decide⟩,6), (⟨2, by decide⟩,1), (⟨16, by decide⟩,11), (⟨12, by decide⟩,7), (⟨20, by decide⟩,16), (⟨8, by decide⟩,4), (⟨15, by decide⟩,10), (⟨13, by decide⟩,8), (⟨14, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨19, by decide⟩,15), (⟨9, by decide⟩,5)]⟩,
  ⟨(7/2), [(⟨21, by decide⟩,17), (⟨18, by decide⟩,13), (⟨10, by decide⟩,5), (⟨3, by decide⟩,1), (⟨7, by decide⟩,3), (⟨17, by decide⟩,12), (⟨5, by decide⟩,2), (⟨11, by decide⟩,6), (⟨16, by decide⟩,11), (⟨20, by decide⟩,16), (⟨12, by decide⟩,7), (⟨2, by decide⟩,1), (⟨15, by decide⟩,10), (⟨13, by decide⟩,8), (⟨14, by decide⟩,9), (⟨8, by decide⟩,4), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,15), (⟨6, by decide⟩,3), (⟨9, by decide⟩,5)]⟩,
  ⟨(85/22), [(⟨7, by decide⟩,3), (⟨11, by decide⟩,6), (⟨3, by decide⟩,1), (⟨15, by decide⟩,10), (⟨12, by decide⟩,7), (⟨5, by decide⟩,2), (⟨14, by decide⟩,9), (⟨13, by decide⟩,8), (⟨19, by decide⟩,15), (⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨21, by decide⟩,18), (⟨18, by decide⟩,14), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨9, by decide⟩,5), (⟨1, by decide⟩,1), (⟨17, by decide⟩,13), (⟨10, by decide⟩,6), (⟨20, by decide⟩,17), (⟨16, by decide⟩,12)]⟩,
  ⟨(65/16), [(⟨3, by decide⟩,1), (⟨5, by decide⟩,2), (⟨21, by decide⟩,18), (⟨8, by decide⟩,4), (⟨18, by decide⟩,14), (⟨2, by decide⟩,1), (⟨9, by decide⟩,5), (⟨17, by decide⟩,13), (⟨6, by decide⟩,3), (⟨20, by decide⟩,17), (⟨4, by decide⟩,2), (⟨10, by decide⟩,6), (⟨1, by decide⟩,1), (⟨16, by decide⟩,12), (⟨11, by decide⟩,7), (⟨15, by decide⟩,11), (⟨7, by decide⟩,4), (⟨19, by decide⟩,16), (⟨12, by decide⟩,8), (⟨14, by decide⟩,10), (⟨13, by decide⟩,9)]⟩,
  ⟨(179/42), [(⟨3, by decide⟩,1), (⟨5, by decide⟩,2), (⟨18, by decide⟩,14), (⟨8, by decide⟩,4), (⟨17, by decide⟩,13), (⟨2, by decide⟩,1), (⟨20, by decide⟩,17), (⟨9, by decide⟩,5), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨16, by decide⟩,12), (⟨10, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,11), (⟨11, by decide⟩,7), (⟨19, by decide⟩,16), (⟨14, by decide⟩,10), (⟨12, by decide⟩,8), (⟨7, by decide⟩,4), (⟨13, by decide⟩,9), (⟨21, by decide⟩,19)]⟩,
  ⟨(9/2), [(⟨18, by decide⟩,14), (⟨5, by decide⟩,2), (⟨8, by decide⟩,4), (⟨20, by decide⟩,17), (⟨17, by decide⟩,13), (⟨9, by decide⟩,5), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨16, by decide⟩,12), (⟨4, by decide⟩,2), (⟨10, by decide⟩,6), (⟨15, by decide⟩,11), (⟨19, by decide⟩,16), (⟨11, by decide⟩,7), (⟨1, by decide⟩,1), (⟨14, by decide⟩,10), (⟨12, by decide⟩,8), (⟨13, by decide⟩,9), (⟨21, by decide⟩,19), (⟨7, by decide⟩,4), (⟨3, by decide⟩,2)]⟩,
  ⟨(107/22), [(⟨16, by decide⟩,12), (⟨9, by decide⟩,5), (⟨19, by decide⟩,16), (⟨15, by decide⟩,11), (⟨6, by decide⟩,3), (⟨21, by decide⟩,19), (⟨10, by decide⟩,6), (⟨2, by decide⟩,1), (⟨14, by decide⟩,10), (⟨4, by decide⟩,2), (⟨11, by decide⟩,7), (⟨13, by decide⟩,9), (⟨12, by decide⟩,8), (⟨18, by decide⟩,15), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨20, by decide⟩,18), (⟨17, by decide⟩,14), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨8, by decide⟩,5)]⟩,
  ⟨(81/16), [(⟨9, by decide⟩,5), (⟨15, by decide⟩,11), (⟨10, by decide⟩,6), (⟨14, by decide⟩,10), (⟨6, by decide⟩,3), (⟨11, by decide⟩,7), (⟨13, by decide⟩,9), (⟨18, by decide⟩,15), (⟨2, by decide⟩,1), (⟨12, by decide⟩,8), (⟨4, by decide⟩,2), (⟨20, by decide⟩,18), (⟨7, by decide⟩,4), (⟨17, by decide⟩,14), (⟨1, by decide⟩,1), (⟨8, by decide⟩,5), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨16, by decide⟩,13), (⟨19, by decide⟩,17), (⟨21, by decide⟩,20)]⟩,
  ⟨(95/18), [(⟨14, by decide⟩,10), (⟨10, by decide⟩,6), (⟨18, by decide⟩,15), (⟨13, by decide⟩,9), (⟨11, by decide⟩,7), (⟨6, by decide⟩,3), (⟨12, by decide⟩,8), (⟨20, by decide⟩,18), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨17, by decide⟩,14), (⟨7, by decide⟩,4), (⟨16, by decide⟩,13), (⟨1, by decide⟩,1), (⟨19, by decide⟩,17), (⟨8, by decide⟩,5), (⟨21, by decide⟩,20), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨15, by decide⟩,12), (⟨9, by decide⟩,6)]⟩,
  ⟨(11/2), [(⟨6, by decide⟩,3), (⟨17, by decide⟩,14), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨7, by decide⟩,4), (⟨19, by decide⟩,17), (⟨21, by decide⟩,20), (⟨16, by decide⟩,13), (⟨8, by decide⟩,5), (⟨1, by decide⟩,1), (⟨15, by decide⟩,12), (⟨5, by decide⟩,3), (⟨9, by decide⟩,6), (⟨3, by decide⟩,2), (⟨18, by decide⟩,16), (⟨14, by decide⟩,11), (⟨10, by decide⟩,7), (⟨13, by decide⟩,10), (⟨20, by decide⟩,19), (⟨11, by decide⟩,8), (⟨12, by decide⟩,9)]⟩,
  ⟨(129/22), [(⟨19, by decide⟩,17), (⟨16, by decide⟩,13), (⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨7, by decide⟩,4), (⟨15, by decide⟩,12), (⟨8, by decide⟩,5), (⟨18, by decide⟩,16), (⟨20, by decide⟩,19), (⟨14, by decide⟩,11), (⟨5, by decide⟩,3), (⟨9, by decide⟩,6), (⟨1, by decide⟩,1), (⟨13, by decide⟩,10), (⟨10, by decide⟩,7), (⟨3, by decide⟩,2), (⟨12, by decide⟩,9), (⟨11, by decide⟩,8), (⟨17, by decide⟩,15), (⟨6, by decide⟩,4), (⟨21, by decide⟩,21)]⟩,
  ⟨(97/16), [(⟨4, by decide⟩,2), (⟨7, by decide⟩,4), (⟨2, by decide⟩,1), (⟨15, by decide⟩,12), (⟨18, by decide⟩,16), (⟨8, by decide⟩,5), (⟨20, by decide⟩,19), (⟨14, by decide⟩,11), (⟨9, by decide⟩,6), (⟨5, by decide⟩,3), (⟨13, by decide⟩,10), (⟨1, by decide⟩,1), (⟨10, by decide⟩,7), (⟨12, by decide⟩,9), (⟨11, by decide⟩,8), (⟨17, by decide⟩,15), (⟨3, by decide⟩,2), (⟨21, by decide⟩,21), (⟨19, by decide⟩,18), (⟨6, by decide⟩,4), (⟨16, by decide⟩,14)]⟩
]
private theorem ramsey22Paths2Part1_checked :
    ramseyCellCheck 17 (1/2) 4 (97/16) (⟨0, by decide⟩ : Fin 22) (49/16)
      ramsey22Paths2Part1 = true := by decide +kernel

private def ramsey22Paths2Part2 : List (RamseyCell 22) := [
  ⟨(113/18), [(⟨7, by decide⟩,4), (⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨14, by decide⟩,11), (⟨8, by decide⟩,5), (⟨13, by decide⟩,10), (⟨17, by decide⟩,15), (⟨9, by decide⟩,6), (⟨12, by decide⟩,9), (⟨21, by decide⟩,21), (⟨10, by decide⟩,7), (⟨5, by decide⟩,3), (⟨11, by decide⟩,8), (⟨19, by decide⟩,18), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨16, by decide⟩,14), (⟨6, by decide⟩,4), (⟨15, by decide⟩,13), (⟨18, by decide⟩,17), (⟨20, by decide⟩,20)]⟩,
  ⟨(13/2), [(⟨4, by decide⟩,2), (⟨8, by decide⟩,5), (⟨2, by decide⟩,1), (⟨17, by decide⟩,15), (⟨13, by decide⟩,10), (⟨21, by decide⟩,21), (⟨9, by decide⟩,6), (⟨19, by decide⟩,18), (⟨12, by decide⟩,9), (⟨10, by decide⟩,7), (⟨11, by decide⟩,8), (⟨5, by decide⟩,3), (⟨16, by decide⟩,14), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨18, by decide⟩,17), (⟨20, by decide⟩,20), (⟨15, by decide⟩,13), (⟨7, by decide⟩,5), (⟨14, by decide⟩,12)]⟩,
  ⟨(151/22), [(⟨12, by decide⟩,9), (⟨2, by decide⟩,1), (⟨9, by decide⟩,6), (⟨11, by decide⟩,8), (⟨10, by decide⟩,7), (⟨16, by decide⟩,14), (⟨5, by decide⟩,3), (⟨20, by decide⟩,20), (⟨18, by decide⟩,17), (⟨15, by decide⟩,13), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨6, by decide⟩,4), (⟨14, by decide⟩,12), (⟨7, by decide⟩,5), (⟨21, by decide⟩,22), (⟨17, by decide⟩,16), (⟨13, by decide⟩,11), (⟨4, by decide⟩,3), (⟨19, by decide⟩,19), (⟨8, by decide⟩,6)]⟩,
  ⟨(185/26), [(⟨2, by decide⟩,1), (⟨20, by decide⟩,20), (⟨18, by decide⟩,17), (⟨5, by decide⟩,3), (⟨15, by decide⟩,13), (⟨21, by decide⟩,22), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨14, by decide⟩,12), (⟨1, by decide⟩,1), (⟨17, by decide⟩,16), (⟨19, by decide⟩,19), (⟨7, by decide⟩,5), (⟨13, by decide⟩,11), (⟨8, by decide⟩,6), (⟨12, by decide⟩,10), (⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨16, by decide⟩,15), (⟨11, by decide⟩,9), (⟨10, by decide⟩,8)]⟩,
  ⟨(193/26), [(⟨15, by decide⟩,13), (⟨2, by decide⟩,1), (⟨21, by decide⟩,22), (⟨5, by decide⟩,3), (⟨17, by decide⟩,16), (⟨14, by decide⟩,12), (⟨19, by decide⟩,19), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨13, by decide⟩,11), (⟨1, by decide⟩,1), (⟨7, by decide⟩,5), (⟨12, by decide⟩,10), (⟨16, by decide⟩,15), (⟨8, by decide⟩,6), (⟨20, by decide⟩,21), (⟨11, by decide⟩,9), (⟨9, by decide⟩,7), (⟨10, by decide⟩,8), (⟨18, by decide⟩,18), (⟨4, by decide⟩,3)]⟩,
  ⟨(15/2), [(⟨2, by decide⟩,1), (⟨5, by decide⟩,3), (⟨17, by decide⟩,16), (⟨19, by decide⟩,19), (⟨14, by decide⟩,12), (⟨6, by decide⟩,4), (⟨13, by decide⟩,11), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨7, by decide⟩,5), (⟨16, by decide⟩,15), (⟨12, by decide⟩,10), (⟨20, by decide⟩,21), (⟨8, by decide⟩,6), (⟨11, by decide⟩,9), (⟨18, by decide⟩,18), (⟨9, by decide⟩,7), (⟨10, by decide⟩,8), (⟨4, by decide⟩,3), (⟨15, by decide⟩,14), (⟨21, by decide⟩,23)]⟩,
  ⟨(173/22), [(⟨5, by decide⟩,3), (⟨13, by decide⟩,11), (⟨6, by decide⟩,4), (⟨20, by decide⟩,21), (⟨16, by decide⟩,15), (⟨12, by decide⟩,10), (⟨3, by decide⟩,2), (⟨18, by decide⟩,18), (⟨7, by decide⟩,5), (⟨11, by decide⟩,9), (⟨1, by decide⟩,1), (⟨8, by decide⟩,6), (⟨10, by decide⟩,8), (⟨9, by decide⟩,7), (⟨21, by decide⟩,23), (⟨15, by decide⟩,14), (⟨4, by decide⟩,3), (⟨19, by decide⟩,20), (⟨17, by decide⟩,17), (⟨14, by decide⟩,13), (⟨2, by decide⟩,2)]⟩,
  ⟨(211/26), [(⟨16, by decide⟩,15), (⟨18, by decide⟩,18), (⟨6, by decide⟩,4), (⟨12, by decide⟩,10), (⟨21, by decide⟩,23), (⟨7, by decide⟩,5), (⟨11, by decide⟩,9), (⟨3, by decide⟩,2), (⟨8, by decide⟩,6), (⟨15, by decide⟩,14), (⟨10, by decide⟩,8), (⟨9, by decide⟩,7), (⟨1, by decide⟩,1), (⟨19, by decide⟩,20), (⟨17, by decide⟩,17), (⟨4, by decide⟩,3), (⟨14, by decide⟩,13), (⟨20, by decide⟩,22), (⟨5, by decide⟩,4), (⟨2, by decide⟩,2), (⟨13, by decide⟩,12)]⟩,
  ⟨(319/38), [(⟨6, by decide⟩,4), (⟨11, by decide⟩,9), (⟨15, by decide⟩,14), (⟨7, by decide⟩,5), (⟨19, by decide⟩,20), (⟨10, by decide⟩,8), (⟨8, by decide⟩,6), (⟨9, by decide⟩,7), (⟨3, by decide⟩,2), (⟨17, by decide⟩,17), (⟨14, by decide⟩,13), (⟨1, by decide⟩,1), (⟨20, by decide⟩,22), (⟨4, by decide⟩,3), (⟨16, by decide⟩,16), (⟨13, by decide⟩,12), (⟨18, by decide⟩,19), (⟨5, by decide⟩,4), (⟨21, by decide⟩,24), (⟨2, by decide⟩,2), (⟨12, by decide⟩,11)]⟩,
  ⟨(17/2), [(⟨6, by decide⟩,4), (⟨15, by decide⟩,14), (⟨11, by decide⟩,9), (⟨19, by decide⟩,20), (⟨7, by decide⟩,5), (⟨10, by decide⟩,8), (⟨17, by decide⟩,17), (⟨8, by decide⟩,6), (⟨9, by decide⟩,7), (⟨3, by decide⟩,2), (⟨14, by decide⟩,13), (⟨20, by decide⟩,22), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨16, by decide⟩,16), (⟨13, by decide⟩,12), (⟨18, by decide⟩,19), (⟨21, by decide⟩,24), (⟨5, by decide⟩,4), (⟨2, by decide⟩,2), (⟨12, by decide⟩,11)]⟩,
  ⟨(107/12), [(⟨14, by decide⟩,13), (⟨18, by decide⟩,19), (⟨21, by decide⟩,24), (⟨3, by decide⟩,2), (⟨16, by decide⟩,16), (⟨13, by decide⟩,12), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨12, by decide⟩,11), (⟨19, by decide⟩,21), (⟨15, by decide⟩,15), (⟨5, by decide⟩,4), (⟨17, by decide⟩,18), (⟨11, by decide⟩,10), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨10, by decide⟩,9), (⟨20, by decide⟩,23), (⟨7, by decide⟩,6), (⟨9, by decide⟩,8), (⟨8, by decide⟩,7)]⟩,
  ⟨(237/26), [(⟨16, by decide⟩,16), (⟨3, by decide⟩,2), (⟨13, by decide⟩,12), (⟨19, by decide⟩,21), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨12, by decide⟩,11), (⟨15, by decide⟩,15), (⟨17, by decide⟩,18), (⟨5, by decide⟩,4), (⟨11, by decide⟩,10), (⟨20, by decide⟩,23), (⟨6, by decide⟩,5), (⟨10, by decide⟩,9), (⟨2, by decide⟩,2), (⟨14, by decide⟩,14), (⟨7, by decide⟩,6), (⟨9, by decide⟩,8), (⟨8, by decide⟩,7), (⟨21, by decide⟩,25), (⟨18, by decide⟩,20)]⟩
]
private theorem ramsey22Paths2Part2_checked :
    ramseyCellCheck 17 (1/2) 4 (237/26) (⟨0, by decide⟩ : Fin 22) (97/16)
      ramsey22Paths2Part2 = true := by decide +kernel

private def ramsey22Paths2Part3 : List (RamseyCell 22) := [
  ⟨(357/38), [(⟨19, by decide⟩,21), (⟨3, by decide⟩,2), (⟨15, by decide⟩,15), (⟨12, by decide⟩,11), (⟨17, by decide⟩,18), (⟨4, by decide⟩,3), (⟨20, by decide⟩,23), (⟨1, by decide⟩,1), (⟨11, by decide⟩,10), (⟨5, by decide⟩,4), (⟨10, by decide⟩,9), (⟨14, by decide⟩,14), (⟨21, by decide⟩,25), (⟨6, by decide⟩,5), (⟨18, by decide⟩,20), (⟨9, by decide⟩,8), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨2, by decide⟩,2), (⟨16, by decide⟩,17), (⟨13, by decide⟩,13)]⟩,
  ⟨(19/2), [(⟨3, by decide⟩,2), (⟨15, by decide⟩,15), (⟨12, by decide⟩,11), (⟨17, by decide⟩,18), (⟨20, by decide⟩,23), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨11, by decide⟩,10), (⟨5, by decide⟩,4), (⟨21, by decide⟩,25), (⟨14, by decide⟩,14), (⟨10, by decide⟩,9), (⟨18, by decide⟩,20), (⟨6, by decide⟩,5), (⟨9, by decide⟩,8), (⟨16, by decide⟩,17), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨2, by decide⟩,2), (⟨13, by decide⟩,13), (⟨19, by decide⟩,22)]⟩,
  ⟨(139/14), [(⟨3, by decide⟩,2), (⟨11, by decide⟩,10), (⟨18, by decide⟩,20), (⟨14, by decide⟩,14), (⟨4, by decide⟩,3), (⟨16, by decide⟩,17), (⟨10, by decide⟩,9), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨9, by decide⟩,8), (⟨19, by decide⟩,22), (⟨6, by decide⟩,5), (⟨8, by decide⟩,7), (⟨7, by decide⟩,6), (⟨13, by decide⟩,13), (⟨17, by decide⟩,19), (⟨20, by decide⟩,24), (⟨2, by decide⟩,2), (⟨15, by decide⟩,16), (⟨12, by decide⟩,12), (⟨21, by decide⟩,26)]⟩,
  ⟨(71/7), [(⟨14, by decide⟩,14), (⟨16, by decide⟩,17), (⟨4, by decide⟩,3), (⟨10, by decide⟩,9), (⟨19, by decide⟩,22), (⟨5, by decide⟩,4), (⟨9, by decide⟩,8), (⟨1, by decide⟩,1), (⟨13, by decide⟩,13), (⟨6, by decide⟩,5), (⟨8, by decide⟩,7), (⟨7, by decide⟩,6), (⟨20, by decide⟩,24), (⟨17, by decide⟩,19), (⟨15, by decide⟩,16), (⟨21, by decide⟩,26), (⟨2, by decide⟩,2), (⟨12, by decide⟩,12), (⟨18, by decide⟩,21), (⟨3, by decide⟩,3), (⟨11, by decide⟩,11)]⟩,
  ⟨(167/16), [(⟨4, by decide⟩,3), (⟨20, by decide⟩,24), (⟨13, by decide⟩,13), (⟨9, by decide⟩,8), (⟨17, by decide⟩,19), (⟨5, by decide⟩,4), (⟨8, by decide⟩,7), (⟨15, by decide⟩,16), (⟨21, by decide⟩,26), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨1, by decide⟩,1), (⟨12, by decide⟩,12), (⟨18, by decide⟩,21), (⟨2, by decide⟩,2), (⟨14, by decide⟩,15), (⟨16, by decide⟩,18), (⟨11, by decide⟩,11), (⟨19, by decide⟩,23), (⟨3, by decide⟩,3), (⟨10, by decide⟩,10)]⟩,
  ⟨(21/2), [(⟨13, by decide⟩,13), (⟨4, by decide⟩,3), (⟨17, by decide⟩,19), (⟨9, by decide⟩,8), (⟨21, by decide⟩,26), (⟨15, by decide⟩,16), (⟨5, by decide⟩,4), (⟨8, by decide⟩,7), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨1, by decide⟩,1), (⟨12, by decide⟩,12), (⟨18, by decide⟩,21), (⟨14, by decide⟩,15), (⟨2, by decide⟩,2), (⟨16, by decide⟩,18), (⟨11, by decide⟩,11), (⟨19, by decide⟩,23), (⟨3, by decide⟩,3), (⟨10, by decide⟩,10), (⟨20, by decide⟩,25)]⟩,
  ⟨(239/22), [(⟨4, by decide⟩,3), (⟨8, by decide⟩,7), (⟨5, by decide⟩,4), (⟨7, by decide⟩,6), (⟨6, by decide⟩,5), (⟨18, by decide⟩,21), (⟨12, by decide⟩,12), (⟨1, by decide⟩,1), (⟨16, by decide⟩,18), (⟨14, by decide⟩,15), (⟨19, by decide⟩,23), (⟨11, by decide⟩,11), (⟨2, by decide⟩,2), (⟨20, by decide⟩,25), (⟨10, by decide⟩,10), (⟨3, by decide⟩,3), (⟨17, by decide⟩,20), (⟨21, by decide⟩,27), (⟨13, by decide⟩,14), (⟨9, by decide⟩,9), (⟨15, by decide⟩,17)]⟩,
  ⟨(78/7), [(⟨12, by decide⟩,12), (⟨5, by decide⟩,4), (⟨7, by decide⟩,6), (⟨6, by decide⟩,5), (⟨19, by decide⟩,23), (⟨16, by decide⟩,18), (⟨14, by decide⟩,15), (⟨20, by decide⟩,25), (⟨1, by decide⟩,1), (⟨11, by decide⟩,11), (⟨21, by decide⟩,27), (⟨17, by decide⟩,20), (⟨2, by decide⟩,2), (⟨10, by decide⟩,10), (⟨13, by decide⟩,14), (⟨15, by decide⟩,17), (⟨3, by decide⟩,3), (⟨9, by decide⟩,9), (⟨18, by decide⟩,22), (⟨4, by decide⟩,4), (⟨8, by decide⟩,8)]⟩,
  ⟨(297/26), [(⟨14, by decide⟩,15), (⟨20, by decide⟩,25), (⟨21, by decide⟩,27), (⟨11, by decide⟩,11), (⟨17, by decide⟩,20), (⟨1, by decide⟩,1), (⟨13, by decide⟩,14), (⟨10, by decide⟩,10), (⟨15, by decide⟩,17), (⟨2, by decide⟩,2), (⟨18, by decide⟩,22), (⟨9, by decide⟩,9), (⟨3, by decide⟩,3), (⟨8, by decide⟩,8), (⟨12, by decide⟩,13), (⟨19, by decide⟩,24), (⟨4, by decide⟩,4), (⟨16, by decide⟩,19), (⟨7, by decide⟩,7), (⟨5, by decide⟩,5), (⟨6, by decide⟩,6)]⟩,
  ⟨(23/2), [(⟨11, by decide⟩,11), (⟨17, by decide⟩,20), (⟨13, by decide⟩,14), (⟨1, by decide⟩,1), (⟨15, by decide⟩,17), (⟨10, by decide⟩,10), (⟨18, by decide⟩,22), (⟨2, by decide⟩,2), (⟨9, by decide⟩,9), (⟨19, by decide⟩,24), (⟨12, by decide⟩,13), (⟨3, by decide⟩,3), (⟨16, by decide⟩,19), (⟨8, by decide⟩,8), (⟨20, by decide⟩,26), (⟨14, by decide⟩,16), (⟨4, by decide⟩,4), (⟨7, by decide⟩,7), (⟨5, by decide⟩,5), (⟨6, by decide⟩,6), (⟨21, by decide⟩,28)]⟩,
  ⟨(261/22), [(⟨15, by decide⟩,17), (⟨13, by decide⟩,14), (⟨18, by decide⟩,22), (⟨10, by decide⟩,10), (⟨1, by decide⟩,1), (⟨19, by decide⟩,24), (⟨9, by decide⟩,9), (⟨16, by decide⟩,19), (⟨2, by decide⟩,2), (⟨20, by decide⟩,26), (⟨12, by decide⟩,13), (⟨8, by decide⟩,8), (⟨21, by decide⟩,28), (⟨14, by decide⟩,16), (⟨3, by decide⟩,3), (⟨7, by decide⟩,7), (⟨4, by decide⟩,4), (⟨6, by decide⟩,6), (⟨5, by decide⟩,5), (⟨17, by decide⟩,21), (⟨11, by decide⟩,12)]⟩,
  ⟨(85/7), [(⟨10, by decide⟩,10), (⟨20, by decide⟩,26), (⟨16, by decide⟩,19), (⟨21, by decide⟩,28), (⟨1, by decide⟩,1), (⟨9, by decide⟩,9), (⟨12, by decide⟩,13), (⟨14, by decide⟩,16), (⟨2, by decide⟩,2), (⟨8, by decide⟩,8), (⟨17, by decide⟩,21), (⟨3, by decide⟩,3), (⟨7, by decide⟩,7), (⟨11, by decide⟩,12), (⟨4, by decide⟩,4), (⟨6, by decide⟩,6), (⟨5, by decide⟩,5), (⟨18, by decide⟩,23), (⟨15, by decide⟩,18), (⟨13, by decide⟩,15), (⟨19, by decide⟩,25)]⟩
]
private theorem ramsey22Paths2Part3_checked :
    ramseyCellCheck 17 (1/2) 4 (85/7) (⟨0, by decide⟩ : Fin 22) (237/26)
      ramsey22Paths2Part3 = true := by decide +kernel

private def ramsey22Paths2Part4 : List (RamseyCell 22) := [
  ⟨(199/16), [(⟨12, by decide⟩,13), (⟨9, by decide⟩,9), (⟨14, by decide⟩,16), (⟨17, by decide⟩,21), (⟨1, by decide⟩,1), (⟨8, by decide⟩,8), (⟨2, by decide⟩,2), (⟨18, by decide⟩,23), (⟨11, by decide⟩,12), (⟨7, by decide⟩,7), (⟨15, by decide⟩,18), (⟨3, by decide⟩,3), (⟨6, by decide⟩,6), (⟨4, by decide⟩,4), (⟨13, by decide⟩,15), (⟨5, by decide⟩,5), (⟨19, by decide⟩,25), (⟨20, by decide⟩,27), (⟨10, by decide⟩,11), (⟨21, by decide⟩,29), (⟨16, by decide⟩,20)]⟩,
  ⟨(25/2), [(⟨9, by decide⟩,9), (⟨17, by decide⟩,21), (⟨1, by decide⟩,1), (⟨8, by decide⟩,8), (⟨18, by decide⟩,23), (⟨11, by decide⟩,12), (⟨15, by decide⟩,18), (⟨2, by decide⟩,2), (⟨7, by decide⟩,7), (⟨19, by decide⟩,25), (⟨13, by decide⟩,15), (⟨3, by decide⟩,3), (⟨6, by decide⟩,6), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨20, by decide⟩,27), (⟨21, by decide⟩,29), (⟨10, by decide⟩,11), (⟨16, by decide⟩,20), (⟨12, by decide⟩,14), (⟨14, by decide⟩,17)]⟩,
  ⟨(489/38), [(⟨18, by decide⟩,23), (⟨8, by decide⟩,8), (⟨15, by decide⟩,18), (⟨1, by decide⟩,1), (⟨19, by decide⟩,25), (⟨11, by decide⟩,12), (⟨20, by decide⟩,27), (⟨7, by decide⟩,7), (⟨13, by decide⟩,15), (⟨21, by decide⟩,29), (⟨2, by decide⟩,2), (⟨6, by decide⟩,6), (⟨3, by decide⟩,3), (⟨5, by decide⟩,5), (⟨4, by decide⟩,4), (⟨16, by decide⟩,20), (⟨10, by decide⟩,11), (⟨14, by decide⟩,17), (⟨12, by decide⟩,14), (⟨17, by decide⟩,22), (⟨9, by decide⟩,10)]⟩,
  ⟨(345/26), [(⟨11, by decide⟩,12), (⟨13, by decide⟩,15), (⟨7, by decide⟩,7), (⟨16, by decide⟩,20), (⟨1, by decide⟩,1), (⟨6, by decide⟩,6), (⟨2, by decide⟩,2), (⟨10, by decide⟩,11), (⟨5, by decide⟩,5), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨17, by decide⟩,22), (⟨14, by decide⟩,17), (⟨12, by decide⟩,14), (⟨18, by decide⟩,24), (⟨9, by decide⟩,10), (⟨19, by decide⟩,26), (⟨15, by decide⟩,19), (⟨20, by decide⟩,28), (⟨21, by decide⟩,30), (⟨8, by decide⟩,9)]⟩,
  ⟨(27/2), [(⟨7, by decide⟩,7), (⟨1, by decide⟩,1), (⟨17, by decide⟩,22), (⟨10, by decide⟩,11), (⟨6, by decide⟩,6), (⟨14, by decide⟩,17), (⟨2, by decide⟩,2), (⟨5, by decide⟩,5), (⟨3, by decide⟩,3), (⟨12, by decide⟩,14), (⟨4, by decide⟩,4), (⟨18, by decide⟩,24), (⟨19, by decide⟩,26), (⟨9, by decide⟩,10), (⟨20, by decide⟩,28), (⟨21, by decide⟩,30), (⟨15, by decide⟩,19), (⟨11, by decide⟩,13), (⟨8, by decide⟩,9), (⟨13, by decide⟩,16), (⟨16, by decide⟩,21)]⟩,
  ⟨(527/38), [(⟨10, by decide⟩,11), (⟨19, by decide⟩,26), (⟨12, by decide⟩,14), (⟨6, by decide⟩,6), (⟨21, by decide⟩,30), (⟨20, by decide⟩,28), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨15, by decide⟩,19), (⟨3, by decide⟩,3), (⟨9, by decide⟩,10), (⟨13, by decide⟩,16), (⟨11, by decide⟩,13), (⟨16, by decide⟩,21), (⟨8, by decide⟩,9), (⟨17, by decide⟩,23), (⟨7, by decide⟩,8), (⟨14, by decide⟩,18), (⟨18, by decide⟩,25)]⟩,
  ⟨(371/26), [(⟨5, by decide⟩,5), (⟨1, by decide⟩,1), (⟨9, by decide⟩,10), (⟨4, by decide⟩,4), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨16, by decide⟩,21), (⟨13, by decide⟩,16), (⟨11, by decide⟩,13), (⟨17, by decide⟩,23), (⟨8, by decide⟩,9), (⟨18, by decide⟩,25), (⟨14, by decide⟩,18), (⟨21, by decide⟩,31), (⟨19, by decide⟩,27), (⟨20, by decide⟩,29), (⟨7, by decide⟩,8), (⟨10, by decide⟩,12), (⟨12, by decide⟩,15), (⟨6, by decide⟩,7), (⟨15, by decide⟩,20)]⟩,
  ⟨(29/2), [(⟨5, by decide⟩,5), (⟨16, by decide⟩,21), (⟨9, by decide⟩,10), (⟨1, by decide⟩,1), (⟨13, by decide⟩,16), (⟨4, by decide⟩,4), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨11, by decide⟩,13), (⟨17, by decide⟩,23), (⟨18, by decide⟩,25), (⟨8, by decide⟩,9), (⟨21, by decide⟩,31), (⟨19, by decide⟩,27), (⟨20, by decide⟩,29), (⟨14, by decide⟩,18), (⟨10, by decide⟩,12), (⟨7, by decide⟩,8), (⟨12, by decide⟩,15), (⟨15, by decide⟩,20), (⟨6, by decide⟩,7)]⟩,
  ⟨(391/26), [(⟨4, by decide⟩,4), (⟨14, by decide⟩,18), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨8, by decide⟩,9), (⟨12, by decide⟩,15), (⟨15, by decide⟩,20), (⟨10, by decide⟩,12), (⟨7, by decide⟩,8), (⟨16, by decide⟩,22), (⟨17, by decide⟩,24), (⟨6, by decide⟩,7), (⟨13, by decide⟩,17), (⟨21, by decide⟩,32), (⟨9, by decide⟩,11), (⟨18, by decide⟩,26), (⟨20, by decide⟩,30), (⟨19, by decide⟩,28), (⟨11, by decide⟩,14), (⟨5, by decide⟩,6)]⟩,
  ⟨(31/2), [(⟨12, by decide⟩,15), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨10, by decide⟩,12), (⟨16, by decide⟩,22), (⟨21, by decide⟩,32), (⟨17, by decide⟩,24), (⟨7, by decide⟩,8), (⟨20, by decide⟩,30), (⟨18, by decide⟩,26), (⟨19, by decide⟩,28), (⟨13, by decide⟩,17), (⟨9, by decide⟩,11), (⟨6, by decide⟩,7), (⟨11, by decide⟩,14), (⟨14, by decide⟩,19), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨15, by decide⟩,21), (⟨8, by decide⟩,10)]⟩,
  ⟨(417/26), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨7, by decide⟩,8), (⟨11, by decide⟩,14), (⟨14, by decide⟩,19), (⟨9, by decide⟩,11), (⟨6, by decide⟩,7), (⟨15, by decide⟩,21), (⟨21, by decide⟩,33), (⟨16, by decide⟩,23), (⟨5, by decide⟩,6), (⟨12, by decide⟩,16), (⟨20, by decide⟩,31), (⟨8, by decide⟩,10), (⟨17, by decide⟩,25), (⟨19, by decide⟩,29), (⟨18, by decide⟩,27), (⟨10, by decide⟩,13), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨13, by decide⟩,18)]⟩,
  ⟨(115/7), [(⟨1, by decide⟩,1), (⟨21, by decide⟩,33), (⟨9, by decide⟩,11), (⟨15, by decide⟩,21), (⟨20, by decide⟩,31), (⟨6, by decide⟩,7), (⟨16, by decide⟩,23), (⟨19, by decide⟩,29), (⟨17, by decide⟩,25), (⟨18, by decide⟩,27), (⟨12, by decide⟩,16), (⟨8, by decide⟩,10), (⟨5, by decide⟩,6), (⟨10, by decide⟩,13), (⟨13, by decide⟩,18), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨7, by decide⟩,9), (⟨14, by decide⟩,20), (⟨11, by decide⟩,15), (⟨2, by decide⟩,3)]⟩
]
private theorem ramsey22Paths2Part4_checked :
    ramseyCellCheck 17 (1/2) 4 (115/7) (⟨0, by decide⟩ : Fin 22) (85/7)
      ramsey22Paths2Part4 = true := by decide +kernel

private def ramsey22Paths2Part5 : List (RamseyCell 22) := [
  ⟨(33/2), [(⟨1, by decide⟩,1), (⟨20, by decide⟩,31), (⟨16, by decide⟩,23), (⟨19, by decide⟩,29), (⟨6, by decide⟩,7), (⟨17, by decide⟩,25), (⟨18, by decide⟩,27), (⟨12, by decide⟩,16), (⟨8, by decide⟩,10), (⟨10, by decide⟩,13), (⟨5, by decide⟩,6), (⟨13, by decide⟩,18), (⟨4, by decide⟩,5), (⟨14, by decide⟩,20), (⟨7, by decide⟩,9), (⟨3, by decide⟩,4), (⟨21, by decide⟩,34), (⟨11, by decide⟩,15), (⟨2, by decide⟩,3), (⟨9, by decide⟩,12), (⟨15, by decide⟩,22)]⟩,
  ⟨(271/16), [(⟨6, by decide⟩,7), (⟨10, by decide⟩,13), (⟨13, by decide⟩,18), (⟨8, by decide⟩,10), (⟨5, by decide⟩,6), (⟨21, by decide⟩,34), (⟨14, by decide⟩,20), (⟨20, by decide⟩,32), (⟨4, by decide⟩,5), (⟨11, by decide⟩,15), (⟨15, by decide⟩,22), (⟨7, by decide⟩,9), (⟨19, by decide⟩,30), (⟨16, by decide⟩,24), (⟨9, by decide⟩,12), (⟨18, by decide⟩,28), (⟨17, by decide⟩,26), (⟨3, by decide⟩,4), (⟨2, by decide⟩,3), (⟨12, by decide⟩,17), (⟨1, by decide⟩,2)]⟩,
  ⟨17, [(⟨6, by decide⟩,7), (⟨10, by decide⟩,13), (⟨13, by decide⟩,18), (⟨8, by decide⟩,10), (⟨21, by decide⟩,34), (⟨5, by decide⟩,6), (⟨14, by decide⟩,20), (⟨20, by decide⟩,32), (⟨15, by decide⟩,22), (⟨4, by decide⟩,5), (⟨11, by decide⟩,15), (⟨19, by decide⟩,30), (⟨7, by decide⟩,9), (⟨16, by decide⟩,24), (⟨18, by decide⟩,28), (⟨17, by decide⟩,26), (⟨9, by decide⟩,12), (⟨3, by decide⟩,4), (⟨2, by decide⟩,3), (⟨12, by decide⟩,17), (⟨1, by decide⟩,2)]⟩
]
private theorem ramsey22Paths2Part5_checked :
    ramseyCellCheck 17 (1/2) 4 17 (⟨0, by decide⟩ : Fin 22) (115/7)
      ramsey22Paths2Part5 = true := by decide +kernel

private def ramsey22Join2Part0 := ramsey22Paths2Part0 ++ ramsey22Paths2Part1
private theorem ramsey22Join2Part0_checked :
    ramseyCellCheck 17 (1/2) 4 (97/16) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join2Part0 = true := ramseyCellCheck_append ramsey22Paths2Part0_checked ramsey22Paths2Part1_checked

private def ramsey22Join2Part1 := ramsey22Paths2Part2 ++ ramsey22Paths2Part3
private theorem ramsey22Join2Part1_checked :
    ramseyCellCheck 17 (1/2) 4 (85/7) (⟨0, by decide⟩ : Fin 22) (97/16)
      ramsey22Join2Part1 = true := ramseyCellCheck_append ramsey22Paths2Part2_checked ramsey22Paths2Part3_checked

private def ramsey22Join2Part2 := ramsey22Paths2Part4 ++ ramsey22Paths2Part5
private theorem ramsey22Join2Part2_checked :
    ramseyCellCheck 17 (1/2) 4 17 (⟨0, by decide⟩ : Fin 22) (85/7)
      ramsey22Join2Part2 = true := ramseyCellCheck_append ramsey22Paths2Part4_checked ramsey22Paths2Part5_checked

private def ramsey22Join2Part3 := ramsey22Join2Part0 ++ ramsey22Join2Part1
private theorem ramsey22Join2Part3_checked :
    ramseyCellCheck 17 (1/2) 4 (85/7) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join2Part3 = true := ramseyCellCheck_append ramsey22Join2Part0_checked ramsey22Join2Part1_checked

private def ramsey22Join2Part4 := ramsey22Join2Part3 ++ ramsey22Join2Part2
private theorem ramsey22Join2Part4_checked :
    ramseyCellCheck 17 (1/2) 4 17 (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join2Part4 = true := ramseyCellCheck_append ramsey22Join2Part3_checked ramsey22Join2Part2_checked

private theorem ramsey22Row2 : ramseyMaxGap 17 22 (1/2) = 4 := by
  apply le_antisymm
  · have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramsey22Join2Part4_checked
    have h := ramseyBound_of_numericCover 17 (1/2) 4 22 (by norm_num)
      (by decide) (by norm_num) hcover
    norm_num at h
    exact h
  · apply ramsey22Witness (p := 17) (q := (1/2)) (beta := (33/2))
      (left := 2) (right := 6) <;> try norm_num
    intro k
    fin_cases k
    · exact ⟨0, by norm_num [ramseyLiftValue]⟩
    · exact ⟨1, by norm_num [ramseyLiftValue]⟩
    · exact ⟨3, by norm_num [ramseyLiftValue]⟩
    · exact ⟨4, by norm_num [ramseyLiftValue]⟩
    · exact ⟨5, by norm_num [ramseyLiftValue]⟩
    · exact ⟨6, by norm_num [ramseyLiftValue]⟩
    · exact ⟨7, by norm_num [ramseyLiftValue]⟩
    · exact ⟨9, by norm_num [ramseyLiftValue]⟩
    · exact ⟨10, by norm_num [ramseyLiftValue]⟩
    · exact ⟨12, by norm_num [ramseyLiftValue]⟩
    · exact ⟨13, by norm_num [ramseyLiftValue]⟩
    · exact ⟨15, by norm_num [ramseyLiftValue]⟩
    · exact ⟨16, by norm_num [ramseyLiftValue]⟩
    · exact ⟨18, by norm_num [ramseyLiftValue]⟩
    · exact ⟨20, by norm_num [ramseyLiftValue]⟩
    · exact ⟨22, by norm_num [ramseyLiftValue]⟩
    · exact ⟨24, by norm_num [ramseyLiftValue]⟩
    · exact ⟨25, by norm_num [ramseyLiftValue]⟩
    · exact ⟨27, by norm_num [ramseyLiftValue]⟩
    · exact ⟨30, by norm_num [ramseyLiftValue]⟩
    · exact ⟨32, by norm_num [ramseyLiftValue]⟩
    · exact ⟨34, by norm_num [ramseyLiftValue]⟩

private def ramsey22Paths3Part0 : List (RamseyCell 22) := [
  ⟨(211/585), [(⟨7, by decide⟩,2), (⟨15, by decide⟩,9), (⟨18, by decide⟩,13), (⟨20, by decide⟩,16), (⟨11, by decide⟩,5), (⟨14, by decide⟩,8), (⟨12, by decide⟩,6), (⟨13, by decide⟩,7), (⟨4, by decide⟩,1), (⟨8, by decide⟩,3), (⟨17, by decide⟩,12), (⟨21, by decide⟩,18), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨19, by decide⟩,15), (⟨9, by decide⟩,4), (⟨16, by decide⟩,11), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨10, by decide⟩,5)]⟩,
  ⟨(40/91), [(⟨11, by decide⟩,5), (⟨13, by decide⟩,7), (⟨12, by decide⟩,6), (⟨21, by decide⟩,18), (⟨4, by decide⟩,1), (⟨17, by decide⟩,12), (⟨8, by decide⟩,3), (⟨19, by decide⟩,15), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨16, by decide⟩,11), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨15, by decide⟩,10), (⟨10, by decide⟩,5), (⟨20, by decide⟩,17), (⟨18, by decide⟩,14), (⟨5, by decide⟩,2), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨14, by decide⟩,9)]⟩,
  ⟨(302/507), [(⟨13, by decide⟩,7), (⟨12, by decide⟩,6), (⟨21, by decide⟩,18), (⟨17, by decide⟩,12), (⟨4, by decide⟩,1), (⟨8, by decide⟩,3), (⟨19, by decide⟩,15), (⟨6, by decide⟩,2), (⟨16, by decide⟩,11), (⟨3, by decide⟩,1), (⟨9, by decide⟩,4), (⟨15, by decide⟩,10), (⟨2, by decide⟩,1), (⟨20, by decide⟩,17), (⟨10, by decide⟩,5), (⟨18, by decide⟩,14), (⟨5, by decide⟩,2), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨14, by decide⟩,9), (⟨11, by decide⟩,6)]⟩,
  ⟨(367/429), [(⟨19, by decide⟩,15), (⟨8, by decide⟩,3), (⟨4, by decide⟩,1), (⟨16, by decide⟩,11), (⟨6, by decide⟩,2), (⟨9, by decide⟩,4), (⟨20, by decide⟩,17), (⟨3, by decide⟩,1), (⟨18, by decide⟩,14), (⟨15, by decide⟩,10), (⟨10, by decide⟩,5), (⟨14, by decide⟩,9), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨11, by decide⟩,6), (⟨5, by decide⟩,2), (⟨13, by decide⟩,8), (⟨21, by decide⟩,19), (⟨12, by decide⟩,7), (⟨1, by decide⟩,1), (⟨17, by decide⟩,13)]⟩,
  ⟨(359/351), [(⟨8, by decide⟩,3), (⟨16, by decide⟩,11), (⟨4, by decide⟩,1), (⟨6, by decide⟩,2), (⟨20, by decide⟩,17), (⟨9, by decide⟩,4), (⟨18, by decide⟩,14), (⟨15, by decide⟩,10), (⟨3, by decide⟩,1), (⟨10, by decide⟩,5), (⟨14, by decide⟩,9), (⟨21, by decide⟩,19), (⟨11, by decide⟩,6), (⟨13, by decide⟩,8), (⟨7, by decide⟩,3), (⟨2, by decide⟩,1), (⟨12, by decide⟩,7), (⟨5, by decide⟩,2), (⟨17, by decide⟩,13), (⟨19, by decide⟩,16), (⟨1, by decide⟩,1)]⟩,
  ⟨(251/195), [(⟨4, by decide⟩,1), (⟨18, by decide⟩,14), (⟨15, by decide⟩,10), (⟨6, by decide⟩,2), (⟨9, by decide⟩,4), (⟨21, by decide⟩,19), (⟨14, by decide⟩,9), (⟨10, by decide⟩,5), (⟨3, by decide⟩,1), (⟨13, by decide⟩,8), (⟨11, by decide⟩,6), (⟨17, by decide⟩,13), (⟨12, by decide⟩,7), (⟨19, by decide⟩,16), (⟨7, by decide⟩,3), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨16, by decide⟩,12), (⟨8, by decide⟩,4), (⟨20, by decide⟩,18)]⟩,
  ⟨(1264/819), [(⟨4, by decide⟩,1), (⟨9, by decide⟩,4), (⟨6, by decide⟩,2), (⟨14, by decide⟩,9), (⟨10, by decide⟩,5), (⟨17, by decide⟩,13), (⟨19, by decide⟩,16), (⟨13, by decide⟩,8), (⟨11, by decide⟩,6), (⟨12, by decide⟩,7), (⟨3, by decide⟩,1), (⟨7, by decide⟩,3), (⟨5, by decide⟩,2), (⟨16, by decide⟩,12), (⟨2, by decide⟩,1), (⟨20, by decide⟩,18), (⟨18, by decide⟩,15), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨15, by decide⟩,11), (⟨21, by decide⟩,20)]⟩,
  ⟨(601/351), [(⟨9, by decide⟩,4), (⟨4, by decide⟩,1), (⟨14, by decide⟩,9), (⟨6, by decide⟩,2), (⟨19, by decide⟩,16), (⟨17, by decide⟩,13), (⟨10, by decide⟩,5), (⟨13, by decide⟩,8), (⟨11, by decide⟩,6), (⟨12, by decide⟩,7), (⟨3, by decide⟩,1), (⟨7, by decide⟩,3), (⟨20, by decide⟩,18), (⟨16, by decide⟩,12), (⟨5, by decide⟩,2), (⟨18, by decide⟩,15), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨21, by decide⟩,20), (⟨15, by decide⟩,11), (⟨1, by decide⟩,1)]⟩,
  ⟨(484/273), [(⟨13, by decide⟩,8), (⟨10, by decide⟩,5), (⟨12, by decide⟩,7), (⟨11, by decide⟩,6), (⟨20, by decide⟩,18), (⟨3, by decide⟩,1), (⟨16, by decide⟩,12), (⟨7, by decide⟩,3), (⟨18, by decide⟩,15), (⟨5, by decide⟩,2), (⟨21, by decide⟩,20), (⟨2, by decide⟩,1), (⟨15, by decide⟩,11), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨14, by decide⟩,10), (⟨9, by decide⟩,5), (⟨19, by decide⟩,17), (⟨4, by decide⟩,2), (⟨17, by decide⟩,14), (⟨6, by decide⟩,3)]⟩,
  ⟨(1381/702), [(⟨10, by decide⟩,5), (⟨12, by decide⟩,7), (⟨11, by decide⟩,6), (⟨20, by decide⟩,18), (⟨16, by decide⟩,12), (⟨3, by decide⟩,1), (⟨7, by decide⟩,3), (⟨18, by decide⟩,15), (⟨21, by decide⟩,20), (⟨5, by decide⟩,2), (⟨15, by decide⟩,11), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨14, by decide⟩,10), (⟨19, by decide⟩,17), (⟨1, by decide⟩,1), (⟨17, by decide⟩,14), (⟨9, by decide⟩,5), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨13, by decide⟩,9)]⟩,
  ⟨(202/91), [(⟨16, by decide⟩,12), (⟨18, by decide⟩,15), (⟨21, by decide⟩,20), (⟨7, by decide⟩,3), (⟨3, by decide⟩,1), (⟨15, by decide⟩,11), (⟨5, by decide⟩,2), (⟨8, by decide⟩,4), (⟨19, by decide⟩,17), (⟨17, by decide⟩,14), (⟨2, by decide⟩,1), (⟨14, by decide⟩,10), (⟨9, by decide⟩,5), (⟨13, by decide⟩,9), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨10, by decide⟩,6), (⟨20, by decide⟩,19), (⟨4, by decide⟩,2), (⟨12, by decide⟩,8), (⟨11, by decide⟩,7)]⟩,
  ⟨(1927/819), [(⟨7, by decide⟩,3), (⟨15, by decide⟩,11), (⟨3, by decide⟩,1), (⟨5, by decide⟩,2), (⟨19, by decide⟩,17), (⟨8, by decide⟩,4), (⟨17, by decide⟩,14), (⟨14, by decide⟩,10), (⟨2, by decide⟩,1), (⟨9, by decide⟩,5), (⟨13, by decide⟩,9), (⟨20, by decide⟩,19), (⟨10, by decide⟩,6), (⟨12, by decide⟩,8), (⟨6, by decide⟩,3), (⟨1, by decide⟩,1), (⟨11, by decide⟩,7), (⟨4, by decide⟩,2), (⟨16, by decide⟩,13), (⟨18, by decide⟩,16), (⟨21, by decide⟩,21)]⟩
]
private theorem ramsey22Paths3Part0_checked :
    ramseyCellCheck 17 (2/3) (133/39) (1927/819) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Paths3Part0 = true := by decide +kernel

private def ramsey22Paths3Part1 : List (RamseyCell 22) := [
  ⟨(736/273), [(⟨15, by decide⟩,11), (⟨7, by decide⟩,3), (⟨19, by decide⟩,17), (⟨17, by decide⟩,14), (⟨3, by decide⟩,1), (⟨14, by decide⟩,10), (⟨5, by decide⟩,2), (⟨8, by decide⟩,4), (⟨20, by decide⟩,19), (⟨13, by decide⟩,9), (⟨9, by decide⟩,5), (⟨2, by decide⟩,1), (⟨12, by decide⟩,8), (⟨10, by decide⟩,6), (⟨16, by decide⟩,13), (⟨11, by decide⟩,7), (⟨21, by decide⟩,21), (⟨18, by decide⟩,16), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(593/195), [(⟨3, by decide⟩,1), (⟨8, by decide⟩,4), (⟨5, by decide⟩,2), (⟨21, by decide⟩,21), (⟨13, by decide⟩,9), (⟨18, by decide⟩,16), (⟨16, by decide⟩,13), (⟨9, by decide⟩,5), (⟨12, by decide⟩,8), (⟨10, by decide⟩,6), (⟨11, by decide⟩,7), (⟨2, by decide⟩,1), (⟨6, by decide⟩,3), (⟨19, by decide⟩,18), (⟨15, by decide⟩,12), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨17, by decide⟩,15), (⟨7, by decide⟩,4), (⟨20, by decide⟩,20), (⟨14, by decide⟩,11)]⟩,
  ⟨(2083/624), [(⟨5, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,8), (⟨9, by decide⟩,5), (⟨11, by decide⟩,7), (⟨10, by decide⟩,6), (⟨19, by decide⟩,18), (⟨15, by decide⟩,12), (⟨6, by decide⟩,3), (⟨2, by decide⟩,1), (⟨17, by decide⟩,15), (⟨20, by decide⟩,20), (⟨4, by decide⟩,2), (⟨14, by decide⟩,11), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨21, by decide⟩,22), (⟨18, by decide⟩,17), (⟨13, by decide⟩,10), (⟨16, by decide⟩,14), (⟨8, by decide⟩,5)]⟩,
  ⟨(433/117), [(⟨3, by decide⟩,1), (⟨15, by decide⟩,12), (⟨17, by decide⟩,15), (⟨20, by decide⟩,20), (⟨21, by decide⟩,22), (⟨6, by decide⟩,3), (⟨14, by decide⟩,11), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨18, by decide⟩,17), (⟨7, by decide⟩,4), (⟨16, by decide⟩,14), (⟨13, by decide⟩,10), (⟨1, by decide⟩,1), (⟨8, by decide⟩,5), (⟨12, by decide⟩,9), (⟨19, by decide⟩,19), (⟨9, by decide⟩,6), (⟨11, by decide⟩,8), (⟨5, by decide⟩,3), (⟨10, by decide⟩,7)]⟩,
  ⟨(352/91), [(⟨21, by decide⟩,22), (⟨14, by decide⟩,11), (⟨6, by decide⟩,3), (⟨18, by decide⟩,17), (⟨2, by decide⟩,1), (⟨16, by decide⟩,14), (⟨4, by decide⟩,2), (⟨13, by decide⟩,10), (⟨7, by decide⟩,4), (⟨19, by decide⟩,19), (⟨12, by decide⟩,9), (⟨1, by decide⟩,1), (⟨8, by decide⟩,5), (⟨11, by decide⟩,8), (⟨9, by decide⟩,6), (⟨10, by decide⟩,7), (⟨15, by decide⟩,13), (⟨5, by decide⟩,3), (⟨20, by decide⟩,21), (⟨17, by decide⟩,16), (⟨3, by decide⟩,2)]⟩,
  ⟨(2785/663), [(⟨18, by decide⟩,17), (⟨16, by decide⟩,14), (⟨6, by decide⟩,3), (⟨13, by decide⟩,10), (⟨19, by decide⟩,19), (⟨2, by decide⟩,1), (⟨7, by decide⟩,4), (⟨4, by decide⟩,2), (⟨12, by decide⟩,9), (⟨20, by decide⟩,21), (⟨8, by decide⟩,5), (⟨15, by decide⟩,13), (⟨17, by decide⟩,16), (⟨11, by decide⟩,8), (⟨9, by decide⟩,6), (⟨10, by decide⟩,7), (⟨21, by decide⟩,23), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨14, by decide⟩,12)]⟩,
  ⟨(991/234), [(⟨16, by decide⟩,14), (⟨6, by decide⟩,3), (⟨19, by decide⟩,19), (⟨13, by decide⟩,10), (⟨7, by decide⟩,4), (⟨2, by decide⟩,1), (⟨20, by decide⟩,21), (⟨4, by decide⟩,2), (⟨12, by decide⟩,9), (⟨17, by decide⟩,16), (⟨15, by decide⟩,13), (⟨8, by decide⟩,5), (⟨21, by decide⟩,23), (⟨11, by decide⟩,8), (⟨9, by decide⟩,6), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨18, by decide⟩,18), (⟨14, by decide⟩,12), (⟨3, by decide⟩,2)]⟩,
  ⟨(1537/351), [(⟨6, by decide⟩,3), (⟨19, by decide⟩,19), (⟨13, by decide⟩,10), (⟨20, by decide⟩,21), (⟨7, by decide⟩,4), (⟨2, by decide⟩,1), (⟨12, by decide⟩,9), (⟨4, by decide⟩,2), (⟨17, by decide⟩,16), (⟨15, by decide⟩,13), (⟨21, by decide⟩,23), (⟨8, by decide⟩,5), (⟨11, by decide⟩,8), (⟨9, by decide⟩,6), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨18, by decide⟩,18), (⟨14, by decide⟩,12), (⟨3, by decide⟩,2), (⟨16, by decide⟩,15)]⟩,
  ⟨(2915/624), [(⟨20, by decide⟩,21), (⟨21, by decide⟩,23), (⟨17, by decide⟩,16), (⟨12, by decide⟩,9), (⟨15, by decide⟩,13), (⟨7, by decide⟩,4), (⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,8), (⟨8, by decide⟩,5), (⟨10, by decide⟩,7), (⟨9, by decide⟩,6), (⟨18, by decide⟩,18), (⟨14, by decide⟩,12), (⟨5, by decide⟩,3), (⟨1, by decide⟩,1), (⟨16, by decide⟩,15), (⟨19, by decide⟩,20), (⟨3, by decide⟩,2), (⟨13, by decide⟩,11), (⟨6, by decide⟩,4)]⟩,
  ⟨(1334/273), [(⟨7, by decide⟩,4), (⟨11, by decide⟩,8), (⟨8, by decide⟩,5), (⟨4, by decide⟩,2), (⟨18, by decide⟩,18), (⟨10, by decide⟩,7), (⟨2, by decide⟩,1), (⟨9, by decide⟩,6), (⟨14, by decide⟩,12), (⟨16, by decide⟩,15), (⟨19, by decide⟩,20), (⟨5, by decide⟩,3), (⟨1, by decide⟩,1), (⟨20, by decide⟩,22), (⟨13, by decide⟩,11), (⟨3, by decide⟩,2), (⟨21, by decide⟩,24), (⟨6, by decide⟩,4), (⟨17, by decide⟩,17), (⟨15, by decide⟩,14), (⟨12, by decide⟩,10)]⟩,
  ⟨(589/117), [(⟨7, by decide⟩,4), (⟨11, by decide⟩,8), (⟨18, by decide⟩,18), (⟨8, by decide⟩,5), (⟨10, by decide⟩,7), (⟨4, by decide⟩,2), (⟨9, by decide⟩,6), (⟨2, by decide⟩,1), (⟨14, by decide⟩,12), (⟨16, by decide⟩,15), (⟨19, by decide⟩,20), (⟨20, by decide⟩,22), (⟨5, by decide⟩,3), (⟨13, by decide⟩,11), (⟨1, by decide⟩,1), (⟨21, by decide⟩,24), (⟨17, by decide⟩,17), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨15, by decide⟩,14), (⟨12, by decide⟩,10)]⟩,
  ⟨(488/91), [(⟨10, by decide⟩,7), (⟨8, by decide⟩,5), (⟨14, by decide⟩,12), (⟨9, by decide⟩,6), (⟨19, by decide⟩,20), (⟨16, by decide⟩,15), (⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨20, by decide⟩,22), (⟨21, by decide⟩,24), (⟨13, by decide⟩,11), (⟨5, by decide⟩,3), (⟨17, by decide⟩,17), (⟨15, by decide⟩,14), (⟨1, by decide⟩,1), (⟨12, by decide⟩,10), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨18, by decide⟩,19), (⟨11, by decide⟩,9), (⟨7, by decide⟩,5)]⟩
]
private theorem ramsey22Paths3Part1_checked :
    ramseyCellCheck 17 (2/3) (133/39) (488/91) (⟨0, by decide⟩ : Fin 22) (1927/819)
      ramsey22Paths3Part1 = true := by decide +kernel

private def ramsey22Paths3Part2 : List (RamseyCell 22) := [
  ⟨(1223/221), [(⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨13, by decide⟩,11), (⟨17, by decide⟩,17), (⟨15, by decide⟩,14), (⟨5, by decide⟩,3), (⟨12, by decide⟩,10), (⟨18, by decide⟩,19), (⟨1, by decide⟩,1), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨11, by decide⟩,9), (⟨19, by decide⟩,21), (⟨14, by decide⟩,13), (⟨7, by decide⟩,5), (⟨16, by decide⟩,16), (⟨10, by decide⟩,8), (⟨20, by decide⟩,23), (⟨8, by decide⟩,6), (⟨9, by decide⟩,7), (⟨21, by decide⟩,25)]⟩,
  ⟨(1303/234), [(⟨4, by decide⟩,2), (⟨17, by decide⟩,17), (⟨13, by decide⟩,11), (⟨2, by decide⟩,1), (⟨15, by decide⟩,14), (⟨5, by decide⟩,3), (⟨18, by decide⟩,19), (⟨12, by decide⟩,10), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨19, by decide⟩,21), (⟨3, by decide⟩,2), (⟨11, by decide⟩,9), (⟨16, by decide⟩,16), (⟨14, by decide⟩,13), (⟨7, by decide⟩,5), (⟨20, by decide⟩,23), (⟨10, by decide⟩,8), (⟨21, by decide⟩,25), (⟨8, by decide⟩,6), (⟨9, by decide⟩,7)]⟩,
  ⟨(2005/351), [(⟨4, by decide⟩,2), (⟨17, by decide⟩,17), (⟨13, by decide⟩,11), (⟨2, by decide⟩,1), (⟨15, by decide⟩,14), (⟨18, by decide⟩,19), (⟨5, by decide⟩,3), (⟨12, by decide⟩,10), (⟨19, by decide⟩,21), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨11, by decide⟩,9), (⟨3, by decide⟩,2), (⟨16, by decide⟩,16), (⟨14, by decide⟩,13), (⟨20, by decide⟩,23), (⟨7, by decide⟩,5), (⟨10, by decide⟩,8), (⟨21, by decide⟩,25), (⟨8, by decide⟩,6), (⟨9, by decide⟩,7)]⟩,
  ⟨(1249/208), [(⟨15, by decide⟩,14), (⟨18, by decide⟩,19), (⟨2, by decide⟩,1), (⟨12, by decide⟩,10), (⟨5, by decide⟩,3), (⟨19, by decide⟩,21), (⟨20, by decide⟩,23), (⟨16, by decide⟩,16), (⟨11, by decide⟩,9), (⟨21, by decide⟩,25), (⟨14, by decide⟩,13), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨10, by decide⟩,8), (⟨7, by decide⟩,5), (⟨9, by decide⟩,7), (⟨8, by decide⟩,6), (⟨17, by decide⟩,18), (⟨13, by decide⟩,12), (⟨4, by decide⟩,3)]⟩,
  ⟨(566/91), [(⟨19, by decide⟩,21), (⟨12, by decide⟩,10), (⟨2, by decide⟩,1), (⟨20, by decide⟩,23), (⟨21, by decide⟩,25), (⟨5, by decide⟩,3), (⟨16, by decide⟩,16), (⟨14, by decide⟩,13), (⟨11, by decide⟩,9), (⟨6, by decide⟩,4), (⟨10, by decide⟩,8), (⟨3, by decide⟩,2), (⟨7, by decide⟩,5), (⟨1, by decide⟩,1), (⟨17, by decide⟩,18), (⟨9, by decide⟩,7), (⟨8, by decide⟩,6), (⟨13, by decide⟩,12), (⟨15, by decide⟩,15), (⟨18, by decide⟩,20), (⟨4, by decide⟩,3)]⟩,
  ⟨(1238/195), [(⟨20, by decide⟩,23), (⟨21, by decide⟩,25), (⟨16, by decide⟩,16), (⟨2, by decide⟩,1), (⟨5, by decide⟩,3), (⟨14, by decide⟩,13), (⟨11, by decide⟩,9), (⟨6, by decide⟩,4), (⟨10, by decide⟩,8), (⟨17, by decide⟩,18), (⟨7, by decide⟩,5), (⟨9, by decide⟩,7), (⟨3, by decide⟩,2), (⟨8, by decide⟩,6), (⟨1, by decide⟩,1), (⟨13, by decide⟩,12), (⟨15, by decide⟩,15), (⟨18, by decide⟩,20), (⟨19, by decide⟩,22), (⟨4, by decide⟩,3), (⟨12, by decide⟩,11)]⟩,
  ⟨(1828/273), [(⟨11, by decide⟩,9), (⟨2, by decide⟩,1), (⟨5, by decide⟩,3), (⟨17, by decide⟩,18), (⟨10, by decide⟩,8), (⟨6, by decide⟩,4), (⟨9, by decide⟩,7), (⟨7, by decide⟩,5), (⟨13, by decide⟩,12), (⟨8, by decide⟩,6), (⟨18, by decide⟩,20), (⟨15, by decide⟩,15), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,22), (⟨20, by decide⟩,24), (⟨21, by decide⟩,26), (⟨12, by decide⟩,11), (⟨4, by decide⟩,3), (⟨16, by decide⟩,17), (⟨14, by decide⟩,14)]⟩,
  ⟨(4553/663), [(⟨5, by decide⟩,3), (⟨2, by decide⟩,1), (⟨10, by decide⟩,8), (⟨18, by decide⟩,20), (⟨6, by decide⟩,4), (⟨13, by decide⟩,12), (⟨15, by decide⟩,15), (⟨9, by decide⟩,7), (⟨7, by decide⟩,5), (⟨8, by decide⟩,6), (⟨19, by decide⟩,22), (⟨21, by decide⟩,26), (⟨20, by decide⟩,24), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨12, by decide⟩,11), (⟨16, by decide⟩,17), (⟨14, by decide⟩,14), (⟨4, by decide⟩,3), (⟨11, by decide⟩,10), (⟨17, by decide⟩,19)]⟩,
  ⟨(1615/234), [(⟨10, by decide⟩,8), (⟨2, by decide⟩,1), (⟨15, by decide⟩,15), (⟨13, by decide⟩,12), (⟨19, by decide⟩,22), (⟨6, by decide⟩,4), (⟨9, by decide⟩,7), (⟨21, by decide⟩,26), (⟨20, by decide⟩,24), (⟨7, by decide⟩,5), (⟨8, by decide⟩,6), (⟨3, by decide⟩,2), (⟨16, by decide⟩,17), (⟨12, by decide⟩,11), (⟨1, by decide⟩,1), (⟨14, by decide⟩,14), (⟨4, by decide⟩,3), (⟨17, by decide⟩,19), (⟨11, by decide⟩,10), (⟨5, by decide⟩,4), (⟨18, by decide⟩,21)]⟩,
  ⟨(271/39), [(⟨2, by decide⟩,1), (⟨15, by decide⟩,15), (⟨13, by decide⟩,12), (⟨19, by decide⟩,22), (⟨21, by decide⟩,26), (⟨6, by decide⟩,4), (⟨9, by decide⟩,7), (⟨20, by decide⟩,24), (⟨7, by decide⟩,5), (⟨8, by decide⟩,6), (⟨3, by decide⟩,2), (⟨16, by decide⟩,17), (⟨12, by decide⟩,11), (⟨1, by decide⟩,1), (⟨14, by decide⟩,14), (⟨17, by decide⟩,19), (⟨4, by decide⟩,3), (⟨11, by decide⟩,10), (⟨18, by decide⟩,21), (⟨5, by decide⟩,4), (⟨10, by decide⟩,9)]⟩,
  ⟨(1015/143), [(⟨2, by decide⟩,1), (⟨15, by decide⟩,15), (⟨13, by decide⟩,12), (⟨19, by decide⟩,22), (⟨21, by decide⟩,26), (⟨6, by decide⟩,4), (⟨20, by decide⟩,24), (⟨9, by decide⟩,7), (⟨7, by decide⟩,5), (⟨8, by decide⟩,6), (⟨16, by decide⟩,17), (⟨3, by decide⟩,2), (⟨12, by decide⟩,11), (⟨1, by decide⟩,1), (⟨14, by decide⟩,14), (⟨17, by decide⟩,19), (⟨4, by decide⟩,3), (⟨11, by decide⟩,10), (⟨18, by decide⟩,21), (⟨5, by decide⟩,4), (⟨10, by decide⟩,9)]⟩,
  ⟨(4579/624), [(⟨2, by decide⟩,1), (⟨9, by decide⟩,7), (⟨6, by decide⟩,4), (⟨8, by decide⟩,6), (⟨7, by decide⟩,5), (⟨16, by decide⟩,17), (⟨12, by decide⟩,11), (⟨3, by decide⟩,2), (⟨14, by decide⟩,14), (⟨17, by decide⟩,19), (⟨1, by decide⟩,1), (⟨11, by decide⟩,10), (⟨4, by decide⟩,3), (⟨18, by decide⟩,21), (⟨19, by decide⟩,23), (⟨15, by decide⟩,16), (⟨10, by decide⟩,9), (⟨21, by decide⟩,27), (⟨13, by decide⟩,13), (⟨20, by decide⟩,25), (⟨5, by decide⟩,4)]⟩
]
private theorem ramsey22Paths3Part2_checked :
    ramseyCellCheck 17 (2/3) (133/39) (4579/624) (⟨0, by decide⟩ : Fin 22) (488/91)
      ramsey22Paths3Part2 = true := by decide +kernel

private def ramsey22Paths3Part3 : List (RamseyCell 22) := [
  ⟨(1498/195), [(⟨12, by decide⟩,11), (⟨14, by decide⟩,14), (⟨17, by decide⟩,19), (⟨18, by decide⟩,21), (⟨3, by decide⟩,2), (⟨11, by decide⟩,10), (⟨21, by decide⟩,27), (⟨19, by decide⟩,23), (⟨20, by decide⟩,25), (⟨15, by decide⟩,16), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨13, by decide⟩,13), (⟨10, by decide⟩,9), (⟨5, by decide⟩,4), (⟨9, by decide⟩,8), (⟨16, by decide⟩,18), (⟨6, by decide⟩,5), (⟨8, by decide⟩,7), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6)]⟩,
  ⟨(940/117), [(⟨18, by decide⟩,21), (⟨21, by decide⟩,27), (⟨19, by decide⟩,23), (⟨20, by decide⟩,25), (⟨11, by decide⟩,10), (⟨3, by decide⟩,2), (⟨15, by decide⟩,16), (⟨13, by decide⟩,13), (⟨10, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨16, by decide⟩,18), (⟨9, by decide⟩,8), (⟨5, by decide⟩,4), (⟨8, by decide⟩,7), (⟨6, by decide⟩,5), (⟨12, by decide⟩,12), (⟨7, by decide⟩,6), (⟨17, by decide⟩,20), (⟨14, by decide⟩,15), (⟨2, by decide⟩,2)]⟩,
  ⟨(5437/663), [(⟨11, by decide⟩,10), (⟨15, by decide⟩,16), (⟨13, by decide⟩,13), (⟨3, by decide⟩,2), (⟨10, by decide⟩,9), (⟨16, by decide⟩,18), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨9, by decide⟩,8), (⟨17, by decide⟩,20), (⟨5, by decide⟩,4), (⟨12, by decide⟩,12), (⟨14, by decide⟩,15), (⟨8, by decide⟩,7), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨21, by decide⟩,28), (⟨18, by decide⟩,22), (⟨20, by decide⟩,26), (⟨19, by decide⟩,24), (⟨2, by decide⟩,2)]⟩,
  ⟨(1927/234), [(⟨13, by decide⟩,13), (⟨3, by decide⟩,2), (⟨16, by decide⟩,18), (⟨10, by decide⟩,9), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨17, by decide⟩,20), (⟨9, by decide⟩,8), (⟨14, by decide⟩,15), (⟨12, by decide⟩,12), (⟨21, by decide⟩,28), (⟨5, by decide⟩,4), (⟨18, by decide⟩,22), (⟨8, by decide⟩,7), (⟨20, by decide⟩,26), (⟨6, by decide⟩,5), (⟨19, by decide⟩,24), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨15, by decide⟩,17), (⟨11, by decide⟩,11)]⟩,
  ⟨(323/39), [(⟨13, by decide⟩,13), (⟨3, by decide⟩,2), (⟨16, by decide⟩,18), (⟨10, by decide⟩,9), (⟨17, by decide⟩,20), (⟨4, by decide⟩,3), (⟨9, by decide⟩,8), (⟨1, by decide⟩,1), (⟨14, by decide⟩,15), (⟨21, by decide⟩,28), (⟨12, by decide⟩,12), (⟨18, by decide⟩,22), (⟨5, by decide⟩,4), (⟨8, by decide⟩,7), (⟨20, by decide⟩,26), (⟨19, by decide⟩,24), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨15, by decide⟩,17), (⟨11, by decide⟩,11)]⟩,
  ⟨(3617/429), [(⟨13, by decide⟩,13), (⟨16, by decide⟩,18), (⟨3, by decide⟩,2), (⟨10, by decide⟩,9), (⟨17, by decide⟩,20), (⟨4, by decide⟩,3), (⟨9, by decide⟩,8), (⟨1, by decide⟩,1), (⟨21, by decide⟩,28), (⟨14, by decide⟩,15), (⟨12, by decide⟩,12), (⟨18, by decide⟩,22), (⟨20, by decide⟩,26), (⟨5, by decide⟩,4), (⟨19, by decide⟩,24), (⟨8, by decide⟩,7), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨15, by decide⟩,17), (⟨2, by decide⟩,2), (⟨11, by decide⟩,11)]⟩,
  ⟨(5411/624), [(⟨10, by decide⟩,9), (⟨3, by decide⟩,2), (⟨17, by decide⟩,20), (⟨21, by decide⟩,28), (⟨18, by decide⟩,22), (⟨14, by decide⟩,15), (⟨9, by decide⟩,8), (⟨20, by decide⟩,26), (⟨12, by decide⟩,12), (⟨19, by decide⟩,24), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨8, by decide⟩,7), (⟨5, by decide⟩,4), (⟨7, by decide⟩,6), (⟨6, by decide⟩,5), (⟨15, by decide⟩,17), (⟨11, by decide⟩,11), (⟨2, by decide⟩,2), (⟨13, by decide⟩,14), (⟨16, by decide⟩,19)]⟩,
  ⟨(586/65), [(⟨3, by decide⟩,2), (⟨12, by decide⟩,12), (⟨9, by decide⟩,8), (⟨4, by decide⟩,3), (⟨8, by decide⟩,7), (⟨15, by decide⟩,17), (⟨5, by decide⟩,4), (⟨7, by decide⟩,6), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨11, by decide⟩,11), (⟨13, by decide⟩,14), (⟨16, by decide⟩,19), (⟨21, by decide⟩,29), (⟨17, by decide⟩,21), (⟨2, by decide⟩,2), (⟨10, by decide⟩,10), (⟨20, by decide⟩,27), (⟨18, by decide⟩,23), (⟨19, by decide⟩,25), (⟨14, by decide⟩,16)]⟩,
  ⟨(1096/117), [(⟨3, by decide⟩,2), (⟨15, by decide⟩,17), (⟨8, by decide⟩,7), (⟨4, by decide⟩,3), (⟨7, by decide⟩,6), (⟨5, by decide⟩,4), (⟨11, by decide⟩,11), (⟨6, by decide⟩,5), (⟨16, by decide⟩,19), (⟨13, by decide⟩,14), (⟨1, by decide⟩,1), (⟨21, by decide⟩,29), (⟨17, by decide⟩,21), (⟨20, by decide⟩,27), (⟨18, by decide⟩,23), (⟨19, by decide⟩,25), (⟨10, by decide⟩,10), (⟨2, by decide⟩,2), (⟨14, by decide⟩,16), (⟨12, by decide⟩,13), (⟨9, by decide⟩,9)]⟩,
  ⟨(2107/221), [(⟨8, by decide⟩,7), (⟨21, by decide⟩,29), (⟨16, by decide⟩,19), (⟨4, by decide⟩,3), (⟨11, by decide⟩,11), (⟨13, by decide⟩,14), (⟨7, by decide⟩,6), (⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨20, by decide⟩,27), (⟨17, by decide⟩,21), (⟨19, by decide⟩,25), (⟨18, by decide⟩,23), (⟨1, by decide⟩,1), (⟨10, by decide⟩,10), (⟨14, by decide⟩,16), (⟨12, by decide⟩,13), (⟨2, by decide⟩,2), (⟨9, by decide⟩,9), (⟨15, by decide⟩,18), (⟨3, by decide⟩,3)]⟩,
  ⟨(125/13), [(⟨8, by decide⟩,7), (⟨13, by decide⟩,14), (⟨11, by decide⟩,11), (⟨20, by decide⟩,27), (⟨4, by decide⟩,3), (⟨17, by decide⟩,21), (⟨7, by decide⟩,6), (⟨19, by decide⟩,25), (⟨18, by decide⟩,23), (⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨14, by decide⟩,16), (⟨10, by decide⟩,10), (⟨12, by decide⟩,13), (⟨2, by decide⟩,2), (⟨15, by decide⟩,18), (⟨9, by decide⟩,9), (⟨21, by decide⟩,30), (⟨3, by decide⟩,3), (⟨16, by decide⟩,20)]⟩,
  ⟨(4982/507), [(⟨11, by decide⟩,11), (⟨17, by decide⟩,21), (⟨19, by decide⟩,25), (⟨18, by decide⟩,23), (⟨4, by decide⟩,3), (⟨7, by decide⟩,6), (⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨14, by decide⟩,16), (⟨1, by decide⟩,1), (⟨10, by decide⟩,10), (⟨12, by decide⟩,13), (⟨15, by decide⟩,18), (⟨2, by decide⟩,2), (⟨9, by decide⟩,9), (⟨21, by decide⟩,30), (⟨16, by decide⟩,20), (⟨3, by decide⟩,3), (⟨8, by decide⟩,8), (⟨20, by decide⟩,28), (⟨13, by decide⟩,15)]⟩
]
private theorem ramsey22Paths3Part3_checked :
    ramseyCellCheck 17 (2/3) (133/39) (4982/507) (⟨0, by decide⟩ : Fin 22) (4579/624)
      ramsey22Paths3Part3 = true := by decide +kernel

private def ramsey22Paths3Part4 : List (RamseyCell 22) := [
  ⟨(1174/117), [(⟨7, by decide⟩,6), (⟨4, by decide⟩,3), (⟨6, by decide⟩,5), (⟨5, by decide⟩,4), (⟨14, by decide⟩,16), (⟨10, by decide⟩,10), (⟨1, by decide⟩,1), (⟨12, by decide⟩,13), (⟨15, by decide⟩,18), (⟨21, by decide⟩,30), (⟨9, by decide⟩,9), (⟨2, by decide⟩,2), (⟨16, by decide⟩,20), (⟨20, by decide⟩,28), (⟨17, by decide⟩,22), (⟨13, by decide⟩,15), (⟨8, by decide⟩,8), (⟨19, by decide⟩,26), (⟨18, by decide⟩,24), (⟨11, by decide⟩,12), (⟨3, by decide⟩,3)]⟩,
  ⟨(2018/195), [(⟨5, by decide⟩,4), (⟨10, by decide⟩,10), (⟨21, by decide⟩,30), (⟨12, by decide⟩,13), (⟨15, by decide⟩,18), (⟨20, by decide⟩,28), (⟨16, by decide⟩,20), (⟨1, by decide⟩,1), (⟨9, by decide⟩,9), (⟨19, by decide⟩,26), (⟨17, by decide⟩,22), (⟨18, by decide⟩,24), (⟨13, by decide⟩,15), (⟨2, by decide⟩,2), (⟨11, by decide⟩,12), (⟨8, by decide⟩,8), (⟨3, by decide⟩,3), (⟨7, by decide⟩,7), (⟨14, by decide⟩,17), (⟨4, by decide⟩,4), (⟨6, by decide⟩,6)]⟩,
  ⟨(7465/702), [(⟨20, by decide⟩,28), (⟨16, by decide⟩,20), (⟨19, by decide⟩,26), (⟨17, by decide⟩,22), (⟨18, by decide⟩,24), (⟨9, by decide⟩,9), (⟨1, by decide⟩,1), (⟨13, by decide⟩,15), (⟨11, by decide⟩,12), (⟨8, by decide⟩,8), (⟨2, by decide⟩,2), (⟨14, by decide⟩,17), (⟨7, by decide⟩,7), (⟨21, by decide⟩,31), (⟨3, by decide⟩,3), (⟨6, by decide⟩,6), (⟨4, by decide⟩,4), (⟨10, by decide⟩,11), (⟨5, by decide⟩,5), (⟨15, by decide⟩,19), (⟨12, by decide⟩,14)]⟩,
  ⟨(7205/663), [(⟨9, by decide⟩,9), (⟨13, by decide⟩,15), (⟨11, by decide⟩,12), (⟨1, by decide⟩,1), (⟨8, by decide⟩,8), (⟨21, by decide⟩,31), (⟨14, by decide⟩,17), (⟨2, by decide⟩,2), (⟨7, by decide⟩,7), (⟨20, by decide⟩,29), (⟨15, by decide⟩,19), (⟨3, by decide⟩,3), (⟨10, by decide⟩,11), (⟨12, by decide⟩,14), (⟨6, by decide⟩,6), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨19, by decide⟩,27), (⟨16, by decide⟩,21), (⟨18, by decide⟩,25), (⟨17, by decide⟩,23)]⟩,
  ⟨(427/39), [(⟨13, by decide⟩,15), (⟨9, by decide⟩,9), (⟨11, by decide⟩,12), (⟨21, by decide⟩,31), (⟨1, by decide⟩,1), (⟨14, by decide⟩,17), (⟨8, by decide⟩,8), (⟨20, by decide⟩,29), (⟨2, by decide⟩,2), (⟨15, by decide⟩,19), (⟨7, by decide⟩,7), (⟨12, by decide⟩,14), (⟨10, by decide⟩,11), (⟨19, by decide⟩,27), (⟨3, by decide⟩,3), (⟨16, by decide⟩,21), (⟨6, by decide⟩,6), (⟨18, by decide⟩,25), (⟨4, by decide⟩,4), (⟨17, by decide⟩,23), (⟨5, by decide⟩,5)]⟩,
  ⟨(1886/169), [(⟨9, by decide⟩,9), (⟨21, by decide⟩,31), (⟨11, by decide⟩,12), (⟨14, by decide⟩,17), (⟨1, by decide⟩,1), (⟨8, by decide⟩,8), (⟨20, by decide⟩,29), (⟨15, by decide⟩,19), (⟨2, by decide⟩,2), (⟨7, by decide⟩,7), (⟨19, by decide⟩,27), (⟨12, by decide⟩,14), (⟨10, by decide⟩,11), (⟨16, by decide⟩,21), (⟨18, by decide⟩,25), (⟨17, by decide⟩,23), (⟨3, by decide⟩,3), (⟨6, by decide⟩,6), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨13, by decide⟩,16)]⟩,
  ⟨(1330/117), [(⟨11, by decide⟩,12), (⟨14, by decide⟩,17), (⟨20, by decide⟩,29), (⟨8, by decide⟩,8), (⟨1, by decide⟩,1), (⟨15, by decide⟩,19), (⟨19, by decide⟩,27), (⟨16, by decide⟩,21), (⟨18, by decide⟩,25), (⟨12, by decide⟩,14), (⟨7, by decide⟩,7), (⟨17, by decide⟩,23), (⟨10, by decide⟩,11), (⟨2, by decide⟩,2), (⟨6, by decide⟩,6), (⟨3, by decide⟩,3), (⟨5, by decide⟩,5), (⟨4, by decide⟩,4), (⟨13, by decide⟩,16), (⟨21, by decide⟩,32), (⟨9, by decide⟩,10)]⟩,
  ⟨(8648/741), [(⟨15, by decide⟩,19), (⟨8, by decide⟩,8), (⟨18, by decide⟩,25), (⟨16, by decide⟩,21), (⟨17, by decide⟩,23), (⟨12, by decide⟩,14), (⟨1, by decide⟩,1), (⟨10, by decide⟩,11), (⟨7, by decide⟩,7), (⟨2, by decide⟩,2), (⟨21, by decide⟩,32), (⟨6, by decide⟩,6), (⟨13, by decide⟩,16), (⟨3, by decide⟩,3), (⟨5, by decide⟩,5), (⟨4, by decide⟩,4), (⟨9, by decide⟩,10), (⟨20, by decide⟩,30), (⟨11, by decide⟩,13), (⟨14, by decide⟩,18), (⟨19, by decide⟩,28)]⟩,
  ⟨(4228/351), [(⟨12, by decide⟩,14), (⟨21, by decide⟩,32), (⟨10, by decide⟩,11), (⟨7, by decide⟩,7), (⟨1, by decide⟩,1), (⟨13, by decide⟩,16), (⟨20, by decide⟩,30), (⟨6, by decide⟩,6), (⟨2, by decide⟩,2), (⟨5, by decide⟩,5), (⟨3, by decide⟩,3), (⟨9, by decide⟩,10), (⟨14, by decide⟩,18), (⟨4, by decide⟩,4), (⟨11, by decide⟩,13), (⟨19, by decide⟩,28), (⟨15, by decide⟩,20), (⟨18, by decide⟩,26), (⟨16, by decide⟩,22), (⟨17, by decide⟩,24), (⟨8, by decide⟩,9)]⟩,
  ⟨(470/39), [(⟨10, by decide⟩,11), (⟨7, by decide⟩,7), (⟨20, by decide⟩,30), (⟨13, by decide⟩,16), (⟨1, by decide⟩,1), (⟨6, by decide⟩,6), (⟨19, by decide⟩,28), (⟨14, by decide⟩,18), (⟨2, by decide⟩,2), (⟨9, by decide⟩,10), (⟨11, by decide⟩,13), (⟨5, by decide⟩,5), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨18, by decide⟩,26), (⟨15, by decide⟩,20), (⟨17, by decide⟩,24), (⟨16, by decide⟩,22), (⟨8, by decide⟩,9), (⟨21, by decide⟩,33), (⟨12, by decide⟩,15)]⟩,
  ⟨(2855/234), [(⟨7, by decide⟩,7), (⟨20, by decide⟩,30), (⟨13, by decide⟩,16), (⟨1, by decide⟩,1), (⟨6, by decide⟩,6), (⟨19, by decide⟩,28), (⟨14, by decide⟩,18), (⟨2, by decide⟩,2), (⟨9, by decide⟩,10), (⟨11, by decide⟩,13), (⟨5, by decide⟩,5), (⟨3, by decide⟩,3), (⟨18, by decide⟩,26), (⟨4, by decide⟩,4), (⟨15, by decide⟩,20), (⟨17, by decide⟩,24), (⟨16, by decide⟩,22), (⟨21, by decide⟩,33), (⟨8, by decide⟩,9), (⟨12, by decide⟩,15), (⟨10, by decide⟩,12)]⟩,
  ⟨(4345/351), [(⟨7, by decide⟩,7), (⟨19, by decide⟩,28), (⟨14, by decide⟩,18), (⟨1, by decide⟩,1), (⟨6, by decide⟩,6), (⟨18, by decide⟩,26), (⟨11, by decide⟩,13), (⟨9, by decide⟩,10), (⟨15, by decide⟩,20), (⟨2, by decide⟩,2), (⟨17, by decide⟩,24), (⟨5, by decide⟩,5), (⟨16, by decide⟩,22), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨21, by decide⟩,33), (⟨12, by decide⟩,15), (⟨8, by decide⟩,9), (⟨10, by decide⟩,12), (⟨20, by decide⟩,31), (⟨13, by decide⟩,17)]⟩
]
private theorem ramsey22Paths3Part4_checked :
    ramseyCellCheck 17 (2/3) (133/39) (4345/351) (⟨0, by decide⟩ : Fin 22) (4982/507)
      ramsey22Paths3Part4 = true := by decide +kernel

private def ramsey22Paths3Part5 : List (RamseyCell 22) := [
  ⟨(1486/117), [(⟨18, by decide⟩,26), (⟨15, by decide⟩,20), (⟨17, by decide⟩,24), (⟨11, by decide⟩,13), (⟨16, by decide⟩,22), (⟨6, by decide⟩,6), (⟨9, by decide⟩,10), (⟨21, by decide⟩,33), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨12, by decide⟩,15), (⟨20, by decide⟩,31), (⟨8, by decide⟩,9), (⟨10, by decide⟩,12), (⟨13, by decide⟩,17), (⟨19, by decide⟩,29), (⟨7, by decide⟩,8), (⟨14, by decide⟩,19)]⟩,
  ⟨(846/65), [(⟨9, by decide⟩,10), (⟨6, by decide⟩,6), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨20, by decide⟩,31), (⟨12, by decide⟩,15), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨8, by decide⟩,9), (⟨10, by decide⟩,12), (⟨19, by decide⟩,29), (⟨13, by decide⟩,17), (⟨18, by decide⟩,27), (⟨14, by decide⟩,19), (⟨7, by decide⟩,8), (⟨17, by decide⟩,25), (⟨15, by decide⟩,21), (⟨21, by decide⟩,34), (⟨16, by decide⟩,23), (⟨11, by decide⟩,14)]⟩,
  ⟨(4696/351), [(⟨12, by decide⟩,15), (⟨19, by decide⟩,29), (⟨5, by decide⟩,5), (⟨1, by decide⟩,1), (⟨4, by decide⟩,4), (⟨2, by decide⟩,2), (⟨8, by decide⟩,9), (⟨13, by decide⟩,17), (⟨3, by decide⟩,3), (⟨10, by decide⟩,12), (⟨18, by decide⟩,27), (⟨21, by decide⟩,34), (⟨14, by decide⟩,19), (⟨17, by decide⟩,25), (⟨15, by decide⟩,21), (⟨16, by decide⟩,23), (⟨7, by decide⟩,8), (⟨11, by decide⟩,14), (⟨20, by decide⟩,32), (⟨9, by decide⟩,11), (⟨6, by decide⟩,7)]⟩,
  ⟨(174/13), [(⟨5, by decide⟩,5), (⟨18, by decide⟩,27), (⟨13, by decide⟩,17), (⟨1, by decide⟩,1), (⟨8, by decide⟩,9), (⟨21, by decide⟩,34), (⟨10, by decide⟩,12), (⟨4, by decide⟩,4), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨17, by decide⟩,25), (⟨14, by decide⟩,19), (⟨16, by decide⟩,23), (⟨15, by decide⟩,21), (⟨7, by decide⟩,8), (⟨20, by decide⟩,32), (⟨11, by decide⟩,14), (⟨9, by decide⟩,11), (⟨6, by decide⟩,7), (⟨19, by decide⟩,30), (⟨12, by decide⟩,16)]⟩,
  ⟨(3167/234), [(⟨5, by decide⟩,5), (⟨18, by decide⟩,27), (⟨13, by decide⟩,17), (⟨21, by decide⟩,34), (⟨1, by decide⟩,1), (⟨8, by decide⟩,9), (⟨10, by decide⟩,12), (⟨4, by decide⟩,4), (⟨2, by decide⟩,2), (⟨17, by decide⟩,25), (⟨3, by decide⟩,3), (⟨14, by decide⟩,19), (⟨16, by decide⟩,23), (⟨15, by decide⟩,21), (⟨20, by decide⟩,32), (⟨7, by decide⟩,8), (⟨11, by decide⟩,14), (⟨9, by decide⟩,11), (⟨6, by decide⟩,7), (⟨19, by decide⟩,30), (⟨12, by decide⟩,16)]⟩,
  ⟨(4813/351), [(⟨5, by decide⟩,5), (⟨10, by decide⟩,12), (⟨17, by decide⟩,25), (⟨8, by decide⟩,9), (⟨14, by decide⟩,19), (⟨1, by decide⟩,1), (⟨4, by decide⟩,4), (⟨16, by decide⟩,23), (⟨15, by decide⟩,21), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨20, by decide⟩,32), (⟨11, by decide⟩,14), (⟨7, by decide⟩,8), (⟨9, by decide⟩,11), (⟨19, by decide⟩,30), (⟨12, by decide⟩,16), (⟨6, by decide⟩,7), (⟨18, by decide⟩,28), (⟨21, by decide⟩,35), (⟨13, by decide⟩,18)]⟩,
  ⟨(1642/117), [(⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨11, by decide⟩,14), (⟨19, by decide⟩,30), (⟨7, by decide⟩,8), (⟨9, by decide⟩,11), (⟨12, by decide⟩,16), (⟨21, by decide⟩,35), (⟨18, by decide⟩,28), (⟨6, by decide⟩,7), (⟨13, by decide⟩,18), (⟨17, by decide⟩,26), (⟨14, by decide⟩,20), (⟨16, by decide⟩,24), (⟨10, by decide⟩,13), (⟨15, by decide⟩,22), (⟨5, by decide⟩,6), (⟨8, by decide⟩,10), (⟨20, by decide⟩,33)]⟩,
  ⟨(2798/195), [(⟨4, by decide⟩,4), (⟨19, by decide⟩,30), (⟨11, by decide⟩,14), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨7, by decide⟩,8), (⟨21, by decide⟩,35), (⟨18, by decide⟩,28), (⟨9, by decide⟩,11), (⟨12, by decide⟩,16), (⟨17, by decide⟩,26), (⟨13, by decide⟩,18), (⟨6, by decide⟩,7), (⟨16, by decide⟩,24), (⟨14, by decide⟩,20), (⟨20, by decide⟩,33), (⟨15, by decide⟩,22), (⟨10, by decide⟩,13), (⟨8, by decide⟩,10), (⟨5, by decide⟩,6)]⟩,
  ⟨(956/65), [(⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨7, by decide⟩,8), (⟨12, by decide⟩,16), (⟨2, by decide⟩,2), (⟨9, by decide⟩,11), (⟨17, by decide⟩,26), (⟨20, by decide⟩,33), (⟨13, by decide⟩,18), (⟨16, by decide⟩,24), (⟨14, by decide⟩,20), (⟨15, by decide⟩,22), (⟨6, by decide⟩,7), (⟨10, by decide⟩,13), (⟨19, by decide⟩,31), (⟨8, by decide⟩,10), (⟨5, by decide⟩,6), (⟨21, by decide⟩,36), (⟨11, by decide⟩,15), (⟨18, by decide⟩,29), (⟨4, by decide⟩,5)]⟩,
  ⟨(574/39), [(⟨7, by decide⟩,8), (⟨9, by decide⟩,11), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨16, by decide⟩,24), (⟨2, by decide⟩,2), (⟨13, by decide⟩,18), (⟨15, by decide⟩,22), (⟨14, by decide⟩,20), (⟨6, by decide⟩,7), (⟨19, by decide⟩,31), (⟨10, by decide⟩,13), (⟨21, by decide⟩,36), (⟨8, by decide⟩,10), (⟨5, by decide⟩,6), (⟨18, by decide⟩,29), (⟨11, by decide⟩,15), (⟨4, by decide⟩,5), (⟨17, by decide⟩,27), (⟨12, by decide⟩,17), (⟨20, by decide⟩,34)]⟩,
  ⟨(4033/273), [(⟨7, by decide⟩,8), (⟨9, by decide⟩,11), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨16, by decide⟩,24), (⟨2, by decide⟩,2), (⟨13, by decide⟩,18), (⟨15, by decide⟩,22), (⟨14, by decide⟩,20), (⟨19, by decide⟩,31), (⟨6, by decide⟩,7), (⟨10, by decide⟩,13), (⟨21, by decide⟩,36), (⟨8, by decide⟩,10), (⟨5, by decide⟩,6), (⟨18, by decide⟩,29), (⟨11, by decide⟩,15), (⟨4, by decide⟩,5), (⟨17, by decide⟩,27), (⟨12, by decide⟩,17), (⟨20, by decide⟩,34)]⟩,
  ⟨(2523/169), [(⟨3, by decide⟩,3), (⟨16, by decide⟩,24), (⟨13, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨15, by decide⟩,22), (⟨14, by decide⟩,20), (⟨19, by decide⟩,31), (⟨6, by decide⟩,7), (⟨10, by decide⟩,13), (⟨21, by decide⟩,36), (⟨8, by decide⟩,10), (⟨18, by decide⟩,29), (⟨5, by decide⟩,6), (⟨11, by decide⟩,15), (⟨17, by decide⟩,27), (⟨4, by decide⟩,5), (⟨12, by decide⟩,17), (⟨20, by decide⟩,34), (⟨7, by decide⟩,9), (⟨9, by decide⟩,12)]⟩
]
private theorem ramsey22Paths3Part5_checked :
    ramseyCellCheck 17 (2/3) (133/39) (2523/169) (⟨0, by decide⟩ : Fin 22) (4345/351)
      ramsey22Paths3Part5 = true := by decide +kernel

private def ramsey22Paths3Part6 : List (RamseyCell 22) := [
  ⟨(2172/143), [(⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨19, by decide⟩,31), (⟨21, by decide⟩,36), (⟨10, by decide⟩,13), (⟨6, by decide⟩,7), (⟨18, by decide⟩,29), (⟨8, by decide⟩,10), (⟨11, by decide⟩,15), (⟨5, by decide⟩,6), (⟨17, by decide⟩,27), (⟨20, by decide⟩,34), (⟨12, by decide⟩,17), (⟨4, by decide⟩,5), (⟨16, by decide⟩,25), (⟨9, by decide⟩,12), (⟨7, by decide⟩,9), (⟨13, by decide⟩,19), (⟨15, by decide⟩,23), (⟨14, by decide⟩,21)]⟩,
  ⟨(5390/351), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨10, by decide⟩,13), (⟨18, by decide⟩,29), (⟨6, by decide⟩,7), (⟨8, by decide⟩,10), (⟨11, by decide⟩,15), (⟨20, by decide⟩,34), (⟨17, by decide⟩,27), (⟨5, by decide⟩,6), (⟨12, by decide⟩,17), (⟨16, by decide⟩,25), (⟨13, by decide⟩,19), (⟨15, by decide⟩,23), (⟨9, by decide⟩,12), (⟨4, by decide⟩,5), (⟨14, by decide⟩,21), (⟨7, by decide⟩,9), (⟨19, by decide⟩,32), (⟨21, by decide⟩,37), (⟨3, by decide⟩,4)]⟩,
  ⟨(1837/117), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨6, by decide⟩,7), (⟨20, by decide⟩,34), (⟨17, by decide⟩,27), (⟨8, by decide⟩,10), (⟨11, by decide⟩,15), (⟨16, by decide⟩,25), (⟨12, by decide⟩,17), (⟨5, by decide⟩,6), (⟨15, by decide⟩,23), (⟨13, by decide⟩,19), (⟨19, by decide⟩,32), (⟨14, by decide⟩,21), (⟨21, by decide⟩,37), (⟨9, by decide⟩,12), (⟨7, by decide⟩,9), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨18, by decide⟩,30), (⟨10, by decide⟩,14)]⟩,
  ⟨(3128/195), [(⟨1, by decide⟩,1), (⟨8, by decide⟩,10), (⟨16, by decide⟩,25), (⟨21, by decide⟩,37), (⟨19, by decide⟩,32), (⟨12, by decide⟩,17), (⟨15, by decide⟩,23), (⟨13, by decide⟩,19), (⟨14, by decide⟩,21), (⟨5, by decide⟩,6), (⟨9, by decide⟩,12), (⟨18, by decide⟩,30), (⟨7, by decide⟩,9), (⟨4, by decide⟩,5), (⟨20, by decide⟩,35), (⟨10, by decide⟩,14), (⟨17, by decide⟩,28), (⟨3, by decide⟩,4), (⟨2, by decide⟩,3), (⟨6, by decide⟩,8), (⟨11, by decide⟩,16)]⟩,
  ⟨(626/39), [(⟨1, by decide⟩,1), (⟨15, by decide⟩,23), (⟨12, by decide⟩,17), (⟨14, by decide⟩,21), (⟨13, by decide⟩,19), (⟨5, by decide⟩,6), (⟨18, by decide⟩,30), (⟨9, by decide⟩,12), (⟨20, by decide⟩,35), (⟨7, by decide⟩,9), (⟨4, by decide⟩,5), (⟨17, by decide⟩,28), (⟨10, by decide⟩,14), (⟨3, by decide⟩,4), (⟨16, by decide⟩,26), (⟨11, by decide⟩,16), (⟨21, by decide⟩,38), (⟨6, by decide⟩,8), (⟨19, by decide⟩,33), (⟨8, by decide⟩,11), (⟨2, by decide⟩,3)]⟩,
  ⟨(4397/273), [(⟨1, by decide⟩,1), (⟨14, by decide⟩,21), (⟨13, by decide⟩,19), (⟨18, by decide⟩,30), (⟨5, by decide⟩,6), (⟨9, by decide⟩,12), (⟨20, by decide⟩,35), (⟨7, by decide⟩,9), (⟨17, by decide⟩,28), (⟨4, by decide⟩,5), (⟨10, by decide⟩,14), (⟨3, by decide⟩,4), (⟨16, by decide⟩,26), (⟨21, by decide⟩,38), (⟨11, by decide⟩,16), (⟨19, by decide⟩,33), (⟨6, by decide⟩,8), (⟨8, by decide⟩,11), (⟨2, by decide⟩,3), (⟨15, by decide⟩,24), (⟨12, by decide⟩,18)]⟩,
  ⟨(8245/507), [(⟨1, by decide⟩,1), (⟨14, by decide⟩,21), (⟨13, by decide⟩,19), (⟨18, by decide⟩,30), (⟨5, by decide⟩,6), (⟨9, by decide⟩,12), (⟨20, by decide⟩,35), (⟨7, by decide⟩,9), (⟨17, by decide⟩,28), (⟨4, by decide⟩,5), (⟨10, by decide⟩,14), (⟨16, by decide⟩,26), (⟨3, by decide⟩,4), (⟨21, by decide⟩,38), (⟨11, by decide⟩,16), (⟨19, by decide⟩,33), (⟨6, by decide⟩,8), (⟨8, by decide⟩,11), (⟨2, by decide⟩,3), (⟨15, by decide⟩,24), (⟨12, by decide⟩,18)]⟩,
  ⟨(7088/429), [(⟨1, by decide⟩,1), (⟨18, by decide⟩,30), (⟨20, by decide⟩,35), (⟨9, by decide⟩,12), (⟨5, by decide⟩,6), (⟨17, by decide⟩,28), (⟨7, by decide⟩,9), (⟨10, by decide⟩,14), (⟨4, by decide⟩,5), (⟨21, by decide⟩,38), (⟨16, by decide⟩,26), (⟨19, by decide⟩,33), (⟨11, by decide⟩,16), (⟨3, by decide⟩,4), (⟨15, by decide⟩,24), (⟨8, by decide⟩,11), (⟨6, by decide⟩,8), (⟨12, by decide⟩,18), (⟨14, by decide⟩,22), (⟨13, by decide⟩,20), (⟨2, by decide⟩,3)]⟩,
  ⟨(5858/351), [(⟨9, by decide⟩,12), (⟨17, by decide⟩,28), (⟨5, by decide⟩,6), (⟨7, by decide⟩,9), (⟨21, by decide⟩,38), (⟨10, by decide⟩,14), (⟨19, by decide⟩,33), (⟨16, by decide⟩,26), (⟨4, by decide⟩,5), (⟨11, by decide⟩,16), (⟨15, by decide⟩,24), (⟨12, by decide⟩,18), (⟨14, by decide⟩,22), (⟨8, by decide⟩,11), (⟨3, by decide⟩,4), (⟨13, by decide⟩,20), (⟨6, by decide⟩,8), (⟨18, by decide⟩,31), (⟨20, by decide⟩,36), (⟨2, by decide⟩,3), (⟨1, by decide⟩,2)]⟩,
  ⟨(1102/65), [(⟨5, by decide⟩,6), (⟨19, by decide⟩,33), (⟨16, by decide⟩,26), (⟨7, by decide⟩,9), (⟨10, by decide⟩,14), (⟨15, by decide⟩,24), (⟨11, by decide⟩,16), (⟨4, by decide⟩,5), (⟨14, by decide⟩,22), (⟨12, by decide⟩,18), (⟨18, by decide⟩,31), (⟨13, by decide⟩,20), (⟨20, by decide⟩,36), (⟨8, by decide⟩,11), (⟨6, by decide⟩,8), (⟨3, by decide⟩,4), (⟨2, by decide⟩,3), (⟨17, by decide⟩,29), (⟨9, by decide⟩,13), (⟨21, by decide⟩,39), (⟨1, by decide⟩,2)]⟩,
  ⟨17, [(⟨5, by decide⟩,6), (⟨16, by decide⟩,26), (⟨7, by decide⟩,9), (⟨10, by decide⟩,14), (⟨15, by decide⟩,24), (⟨11, by decide⟩,16), (⟨4, by decide⟩,5), (⟨14, by decide⟩,22), (⟨18, by decide⟩,31), (⟨12, by decide⟩,18), (⟨20, by decide⟩,36), (⟨13, by decide⟩,20), (⟨8, by decide⟩,11), (⟨6, by decide⟩,8), (⟨3, by decide⟩,4), (⟨17, by decide⟩,29), (⟨2, by decide⟩,3), (⟨21, by decide⟩,39), (⟨9, by decide⟩,13), (⟨1, by decide⟩,2), (⟨19, by decide⟩,34)]⟩
]
private theorem ramsey22Paths3Part6_checked :
    ramseyCellCheck 17 (2/3) (133/39) 17 (⟨0, by decide⟩ : Fin 22) (2523/169)
      ramsey22Paths3Part6 = true := by decide +kernel

private def ramsey22Join3Part0 := ramsey22Paths3Part0 ++ ramsey22Paths3Part1
private theorem ramsey22Join3Part0_checked :
    ramseyCellCheck 17 (2/3) (133/39) (488/91) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join3Part0 = true := ramseyCellCheck_append ramsey22Paths3Part0_checked ramsey22Paths3Part1_checked

private def ramsey22Join3Part1 := ramsey22Paths3Part2 ++ ramsey22Paths3Part3
private theorem ramsey22Join3Part1_checked :
    ramseyCellCheck 17 (2/3) (133/39) (4982/507) (⟨0, by decide⟩ : Fin 22) (488/91)
      ramsey22Join3Part1 = true := ramseyCellCheck_append ramsey22Paths3Part2_checked ramsey22Paths3Part3_checked

private def ramsey22Join3Part2 := ramsey22Paths3Part4 ++ ramsey22Paths3Part5
private theorem ramsey22Join3Part2_checked :
    ramseyCellCheck 17 (2/3) (133/39) (2523/169) (⟨0, by decide⟩ : Fin 22) (4982/507)
      ramsey22Join3Part2 = true := ramseyCellCheck_append ramsey22Paths3Part4_checked ramsey22Paths3Part5_checked

private def ramsey22Join3Part3 := ramsey22Join3Part0 ++ ramsey22Join3Part1
private theorem ramsey22Join3Part3_checked :
    ramseyCellCheck 17 (2/3) (133/39) (4982/507) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join3Part3 = true := ramseyCellCheck_append ramsey22Join3Part0_checked ramsey22Join3Part1_checked

private def ramsey22Join3Part4 := ramsey22Join3Part2 ++ ramsey22Paths3Part6
private theorem ramsey22Join3Part4_checked :
    ramseyCellCheck 17 (2/3) (133/39) 17 (⟨0, by decide⟩ : Fin 22) (4982/507)
      ramsey22Join3Part4 = true := ramseyCellCheck_append ramsey22Join3Part2_checked ramsey22Paths3Part6_checked

private def ramsey22Join3Part5 := ramsey22Join3Part3 ++ ramsey22Join3Part4
private theorem ramsey22Join3Part5_checked :
    ramseyCellCheck 17 (2/3) (133/39) 17 (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join3Part5 = true := ramseyCellCheck_append ramsey22Join3Part3_checked ramsey22Join3Part4_checked

private theorem ramsey22Row3 : ramseyMaxGap 17 22 (2/3) = (133/39) := by
  apply le_antisymm
  · have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramsey22Join3Part5_checked
    have h := ramseyBound_of_numericCover 17 (2/3) (133/39) 22 (by norm_num)
      (by decide) (by norm_num) hcover
    norm_num at h
    exact h
  · apply ramsey22Witness (p := 17) (q := (2/3)) (beta := (626/39))
      (left := (5/3)) (right := (66/13)) <;> try norm_num
    intro k
    fin_cases k
    · exact ⟨0, by norm_num [ramseyLiftValue]⟩
    · exact ⟨1, by norm_num [ramseyLiftValue]⟩
    · exact ⟨3, by norm_num [ramseyLiftValue]⟩
    · exact ⟨4, by norm_num [ramseyLiftValue]⟩
    · exact ⟨5, by norm_num [ramseyLiftValue]⟩
    · exact ⟨6, by norm_num [ramseyLiftValue]⟩
    · exact ⟨8, by norm_num [ramseyLiftValue]⟩
    · exact ⟨9, by norm_num [ramseyLiftValue]⟩
    · exact ⟨11, by norm_num [ramseyLiftValue]⟩
    · exact ⟨12, by norm_num [ramseyLiftValue]⟩
    · exact ⟨14, by norm_num [ramseyLiftValue]⟩
    · exact ⟨16, by norm_num [ramseyLiftValue]⟩
    · exact ⟨17, by norm_num [ramseyLiftValue]⟩
    · exact ⟨19, by norm_num [ramseyLiftValue]⟩
    · exact ⟨21, by norm_num [ramseyLiftValue]⟩
    · exact ⟨23, by norm_num [ramseyLiftValue]⟩
    · exact ⟨26, by norm_num [ramseyLiftValue]⟩
    · exact ⟨28, by norm_num [ramseyLiftValue]⟩
    · exact ⟨30, by norm_num [ramseyLiftValue]⟩
    · exact ⟨33, by norm_num [ramseyLiftValue]⟩
    · exact ⟨35, by norm_num [ramseyLiftValue]⟩
    · exact ⟨38, by norm_num [ramseyLiftValue]⟩

private def ramsey22Paths4Part0 : List (RamseyCell 22) := [
  ⟨(11/70), [(⟨9, by decide⟩,3), (⟨5, by decide⟩,1), (⟨19, by decide⟩,13), (⟨7, by decide⟩,2), (⟨21, by decide⟩,16), (⟨10, by decide⟩,4), (⟨4, by decide⟩,1), (⟨18, by decide⟩,12), (⟨11, by decide⟩,5), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨6, by decide⟩,2), (⟨17, by decide⟩,11), (⟨20, by decide⟩,15), (⟨12, by decide⟩,6), (⟨2, by decide⟩,1), (⟨16, by decide⟩,10), (⟨13, by decide⟩,7), (⟨1, by decide⟩,1), (⟨15, by decide⟩,9), (⟨14, by decide⟩,8)]⟩,
  ⟨(3/10), [(⟨9, by decide⟩,3), (⟨5, by decide⟩,1), (⟨19, by decide⟩,13), (⟨7, by decide⟩,2), (⟨21, by decide⟩,16), (⟨10, by decide⟩,4), (⟨18, by decide⟩,12), (⟨4, by decide⟩,1), (⟨11, by decide⟩,5), (⟨17, by decide⟩,11), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨6, by decide⟩,2), (⟨20, by decide⟩,15), (⟨12, by decide⟩,6), (⟨16, by decide⟩,10), (⟨2, by decide⟩,1), (⟨13, by decide⟩,7), (⟨15, by decide⟩,9), (⟨14, by decide⟩,8), (⟨1, by decide⟩,1)]⟩,
  ⟨(119/200), [(⟨7, by decide⟩,2), (⟨18, by decide⟩,12), (⟨10, by decide⟩,4), (⟨4, by decide⟩,1), (⟨17, by decide⟩,11), (⟨20, by decide⟩,15), (⟨11, by decide⟩,5), (⟨8, by decide⟩,3), (⟨16, by decide⟩,10), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,6), (⟨15, by decide⟩,9), (⟨13, by decide⟩,7), (⟨14, by decide⟩,8), (⟨19, by decide⟩,14), (⟨2, by decide⟩,1), (⟨9, by decide⟩,4), (⟨21, by decide⟩,17), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2)]⟩,
  ⟨(89/120), [(⟨10, by decide⟩,4), (⟨20, by decide⟩,15), (⟨17, by decide⟩,11), (⟨4, by decide⟩,1), (⟨11, by decide⟩,5), (⟨16, by decide⟩,10), (⟨8, by decide⟩,3), (⟨12, by decide⟩,6), (⟨15, by decide⟩,9), (⟨6, by decide⟩,2), (⟨19, by decide⟩,14), (⟨13, by decide⟩,7), (⟨14, by decide⟩,8), (⟨3, by decide⟩,1), (⟨21, by decide⟩,17), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨18, by decide⟩,13), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨7, by decide⟩,3)]⟩,
  ⟨(17/20), [(⟨10, by decide⟩,4), (⟨17, by decide⟩,11), (⟨11, by decide⟩,5), (⟨16, by decide⟩,10), (⟨4, by decide⟩,1), (⟨12, by decide⟩,6), (⟨8, by decide⟩,3), (⟨15, by decide⟩,9), (⟨19, by decide⟩,14), (⟨13, by decide⟩,7), (⟨14, by decide⟩,8), (⟨6, by decide⟩,2), (⟨21, by decide⟩,17), (⟨3, by decide⟩,1), (⟨9, by decide⟩,4), (⟨18, by decide⟩,13), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨7, by decide⟩,3), (⟨20, by decide⟩,16)]⟩,
  ⟨(71/60), [(⟨16, by decide⟩,10), (⟨11, by decide⟩,5), (⟨19, by decide⟩,14), (⟨15, by decide⟩,9), (⟨4, by decide⟩,1), (⟨12, by decide⟩,6), (⟨21, by decide⟩,17), (⟨14, by decide⟩,8), (⟨8, by decide⟩,3), (⟨13, by decide⟩,7), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,13), (⟨9, by decide⟩,4), (⟨20, by decide⟩,16), (⟨2, by decide⟩,1), (⟨17, by decide⟩,12), (⟨5, by decide⟩,2), (⟨7, by decide⟩,3), (⟨10, by decide⟩,5), (⟨1, by decide⟩,1)]⟩,
  ⟨(19/14), [(⟨8, by decide⟩,3), (⟨4, by decide⟩,1), (⟨18, by decide⟩,13), (⟨6, by decide⟩,2), (⟨20, by decide⟩,16), (⟨9, by decide⟩,4), (⟨3, by decide⟩,1), (⟨17, by decide⟩,12), (⟨10, by decide⟩,5), (⟨16, by decide⟩,11), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨5, by decide⟩,2), (⟨19, by decide⟩,15), (⟨21, by decide⟩,18), (⟨11, by decide⟩,6), (⟨15, by decide⟩,10), (⟨1, by decide⟩,1), (⟨12, by decide⟩,7), (⟨14, by decide⟩,9), (⟨13, by decide⟩,8)]⟩,
  ⟨(3/2), [(⟨8, by decide⟩,3), (⟨4, by decide⟩,1), (⟨18, by decide⟩,13), (⟨6, by decide⟩,2), (⟨20, by decide⟩,16), (⟨9, by decide⟩,4), (⟨17, by decide⟩,12), (⟨3, by decide⟩,1), (⟨10, by decide⟩,5), (⟨16, by decide⟩,11), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨5, by decide⟩,2), (⟨19, by decide⟩,15), (⟨21, by decide⟩,18), (⟨11, by decide⟩,6), (⟨15, by decide⟩,10), (⟨1, by decide⟩,1), (⟨12, by decide⟩,7), (⟨14, by decide⟩,9), (⟨13, by decide⟩,8)]⟩,
  ⟨(359/200), [(⟨4, by decide⟩,1), (⟨6, by decide⟩,2), (⟨17, by decide⟩,12), (⟨9, by decide⟩,4), (⟨3, by decide⟩,1), (⟨21, by decide⟩,18), (⟨16, by decide⟩,11), (⟨19, by decide⟩,15), (⟨10, by decide⟩,5), (⟨7, by decide⟩,3), (⟨15, by decide⟩,10), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,6), (⟨14, by decide⟩,9), (⟨12, by decide⟩,7), (⟨13, by decide⟩,8), (⟨18, by decide⟩,14), (⟨1, by decide⟩,1), (⟨8, by decide⟩,4), (⟨20, by decide⟩,17)]⟩,
  ⟨(233/120), [(⟨6, by decide⟩,2), (⟨21, by decide⟩,18), (⟨9, by decide⟩,4), (⟨19, by decide⟩,15), (⟨16, by decide⟩,11), (⟨3, by decide⟩,1), (⟨10, by decide⟩,5), (⟨15, by decide⟩,10), (⟨7, by decide⟩,3), (⟨11, by decide⟩,6), (⟨14, by decide⟩,9), (⟨5, by decide⟩,2), (⟨18, by decide⟩,14), (⟨12, by decide⟩,7), (⟨13, by decide⟩,8), (⟨2, by decide⟩,1), (⟨20, by decide⟩,17), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨17, by decide⟩,13), (⟨4, by decide⟩,2)]⟩,
  ⟨(41/20), [(⟨6, by decide⟩,2), (⟨19, by decide⟩,15), (⟨9, by decide⟩,4), (⟨16, by decide⟩,11), (⟨10, by decide⟩,5), (⟨15, by decide⟩,10), (⟨3, by decide⟩,1), (⟨11, by decide⟩,6), (⟨14, by decide⟩,9), (⟨7, by decide⟩,3), (⟨18, by decide⟩,14), (⟨12, by decide⟩,7), (⟨13, by decide⟩,8), (⟨5, by decide⟩,2), (⟨20, by decide⟩,17), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨17, by decide⟩,13), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨21, by decide⟩,19)]⟩,
  ⟨(349/150), [(⟨9, by decide⟩,4), (⟨15, by decide⟩,10), (⟨10, by decide⟩,5), (⟨3, by decide⟩,1), (⟨18, by decide⟩,14), (⟨14, by decide⟩,9), (⟨11, by decide⟩,6), (⟨7, by decide⟩,3), (⟨20, by decide⟩,17), (⟨13, by decide⟩,8), (⟨12, by decide⟩,7), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,13), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨21, by decide⟩,19), (⟨19, by decide⟩,16), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨16, by decide⟩,12)]⟩
]
private theorem ramsey22Paths4Part0_checked :
    ramseyCellCheck 17 (3/5) (39/10) (349/150) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Paths4Part0 = true := by decide +kernel

private def ramsey22Paths4Part1 : List (RamseyCell 22) := [
  ⟨(179/70), [(⟨11, by decide⟩,6), (⟨13, by decide⟩,8), (⟨12, by decide⟩,7), (⟨7, by decide⟩,3), (⟨3, by decide⟩,1), (⟨17, by decide⟩,13), (⟨21, by decide⟩,19), (⟨5, by decide⟩,2), (⟨19, by decide⟩,16), (⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨16, by decide⟩,12), (⟨9, by decide⟩,5), (⟨1, by decide⟩,1), (⟨15, by decide⟩,11), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨18, by decide⟩,15), (⟨20, by decide⟩,18), (⟨10, by decide⟩,6), (⟨14, by decide⟩,10)]⟩,
  ⟨(27/10), [(⟨11, by decide⟩,6), (⟨13, by decide⟩,8), (⟨12, by decide⟩,7), (⟨7, by decide⟩,3), (⟨3, by decide⟩,1), (⟨17, by decide⟩,13), (⟨21, by decide⟩,19), (⟨5, by decide⟩,2), (⟨19, by decide⟩,16), (⟨8, by decide⟩,4), (⟨16, by decide⟩,12), (⟨2, by decide⟩,1), (⟨9, by decide⟩,5), (⟨15, by decide⟩,11), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨18, by decide⟩,15), (⟨20, by decide⟩,18), (⟨10, by decide⟩,6), (⟨14, by decide⟩,10)]⟩,
  ⟨(477/160), [(⟨21, by decide⟩,19), (⟨17, by decide⟩,13), (⟨7, by decide⟩,3), (⟨19, by decide⟩,16), (⟨3, by decide⟩,1), (⟨5, by decide⟩,2), (⟨16, by decide⟩,12), (⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨15, by decide⟩,11), (⟨20, by decide⟩,18), (⟨18, by decide⟩,15), (⟨9, by decide⟩,5), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨14, by decide⟩,10), (⟨10, by decide⟩,6), (⟨13, by decide⟩,9), (⟨11, by decide⟩,7), (⟨12, by decide⟩,8)]⟩,
  ⟨(377/120), [(⟨16, by decide⟩,12), (⟨3, by decide⟩,1), (⟨5, by decide⟩,2), (⟨20, by decide⟩,18), (⟨8, by decide⟩,4), (⟨18, by decide⟩,15), (⟨15, by decide⟩,11), (⟨2, by decide⟩,1), (⟨9, by decide⟩,5), (⟨14, by decide⟩,10), (⟨21, by decide⟩,20), (⟨6, by decide⟩,3), (⟨10, by decide⟩,6), (⟨13, by decide⟩,9), (⟨4, by decide⟩,2), (⟨17, by decide⟩,14), (⟨11, by decide⟩,7), (⟨12, by decide⟩,8), (⟨1, by decide⟩,1), (⟨19, by decide⟩,17), (⟨7, by decide⟩,4)]⟩,
  ⟨(13/4), [(⟨3, by decide⟩,1), (⟨20, by decide⟩,18), (⟨5, by decide⟩,2), (⟨18, by decide⟩,15), (⟨8, by decide⟩,4), (⟨15, by decide⟩,11), (⟨9, by decide⟩,5), (⟨14, by decide⟩,10), (⟨2, by decide⟩,1), (⟨21, by decide⟩,20), (⟨10, by decide⟩,6), (⟨6, by decide⟩,3), (⟨13, by decide⟩,9), (⟨17, by decide⟩,14), (⟨11, by decide⟩,7), (⟨12, by decide⟩,8), (⟨4, by decide⟩,2), (⟨19, by decide⟩,17), (⟨1, by decide⟩,1), (⟨7, by decide⟩,4), (⟨16, by decide⟩,13)]⟩,
  ⟨(43/12), [(⟨15, by decide⟩,11), (⟨3, by decide⟩,1), (⟨5, by decide⟩,2), (⟨8, by decide⟩,4), (⟨21, by decide⟩,20), (⟨14, by decide⟩,10), (⟨9, by decide⟩,5), (⟨17, by decide⟩,14), (⟨13, by decide⟩,9), (⟨2, by decide⟩,1), (⟨10, by decide⟩,6), (⟨19, by decide⟩,17), (⟨12, by decide⟩,8), (⟨6, by decide⟩,3), (⟨11, by decide⟩,7), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,13), (⟨7, by decide⟩,4), (⟨20, by decide⟩,19), (⟨18, by decide⟩,16)]⟩,
  ⟨(497/130), [(⟨5, by decide⟩,2), (⟨3, by decide⟩,1), (⟨14, by decide⟩,10), (⟨17, by decide⟩,14), (⟨19, by decide⟩,17), (⟨9, by decide⟩,5), (⟨13, by decide⟩,9), (⟨10, by decide⟩,6), (⟨12, by decide⟩,8), (⟨11, by decide⟩,7), (⟨6, by decide⟩,3), (⟨2, by decide⟩,1), (⟨16, by decide⟩,13), (⟨20, by decide⟩,19), (⟨4, by decide⟩,2), (⟨18, by decide⟩,16), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨15, by decide⟩,12), (⟨21, by decide⟩,21), (⟨8, by decide⟩,5)]⟩,
  ⟨(669/160), [(⟨9, by decide⟩,5), (⟨12, by decide⟩,8), (⟨10, by decide⟩,6), (⟨11, by decide⟩,7), (⟨20, by decide⟩,19), (⟨16, by decide⟩,13), (⟨6, by decide⟩,3), (⟨18, by decide⟩,16), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨21, by decide⟩,21), (⟨15, by decide⟩,12), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨14, by decide⟩,11), (⟨19, by decide⟩,18), (⟨17, by decide⟩,15), (⟨8, by decide⟩,5), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨13, by decide⟩,10)]⟩,
  ⟨(569/130), [(⟨11, by decide⟩,7), (⟨18, by decide⟩,16), (⟨21, by decide⟩,21), (⟨6, by decide⟩,3), (⟨15, by decide⟩,12), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨7, by decide⟩,4), (⟨19, by decide⟩,18), (⟨17, by decide⟩,15), (⟨14, by decide⟩,11), (⟨1, by decide⟩,1), (⟨8, by decide⟩,5), (⟨13, by decide⟩,10), (⟨5, by decide⟩,3), (⟨9, by decide⟩,6), (⟨20, by decide⟩,20), (⟨3, by decide⟩,2), (⟨12, by decide⟩,9), (⟨10, by decide⟩,7), (⟨16, by decide⟩,14)]⟩,
  ⟨(321/70), [(⟨15, by decide⟩,12), (⟨6, by decide⟩,3), (⟨19, by decide⟩,18), (⟨2, by decide⟩,1), (⟨17, by decide⟩,15), (⟨4, by decide⟩,2), (⟨14, by decide⟩,11), (⟨7, by decide⟩,4), (⟨13, by decide⟩,10), (⟨8, by decide⟩,5), (⟨20, by decide⟩,20), (⟨1, by decide⟩,1), (⟨12, by decide⟩,9), (⟨9, by decide⟩,6), (⟨16, by decide⟩,14), (⟨5, by decide⟩,3), (⟨11, by decide⟩,8), (⟨10, by decide⟩,7), (⟨18, by decide⟩,17), (⟨3, by decide⟩,2), (⟨21, by decide⟩,22)]⟩,
  ⟨(933/190), [(⟨6, by decide⟩,3), (⟨17, by decide⟩,15), (⟨14, by decide⟩,11), (⟨20, by decide⟩,20), (⟨2, by decide⟩,1), (⟨7, by decide⟩,4), (⟨4, by decide⟩,2), (⟨13, by decide⟩,10), (⟨16, by decide⟩,14), (⟨8, by decide⟩,5), (⟨18, by decide⟩,17), (⟨12, by decide⟩,9), (⟨21, by decide⟩,22), (⟨9, by decide⟩,6), (⟨11, by decide⟩,8), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨15, by decide⟩,13), (⟨19, by decide⟩,19)]⟩,
  ⟨(653/130), [(⟨6, by decide⟩,3), (⟨14, by decide⟩,11), (⟨20, by decide⟩,20), (⟨7, by decide⟩,4), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨13, by decide⟩,10), (⟨16, by decide⟩,14), (⟨18, by decide⟩,17), (⟨8, by decide⟩,5), (⟨21, by decide⟩,22), (⟨12, by decide⟩,9), (⟨9, by decide⟩,6), (⟨11, by decide⟩,8), (⟨10, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,3), (⟨15, by decide⟩,13), (⟨3, by decide⟩,2), (⟨19, by decide⟩,19), (⟨17, by decide⟩,16)]⟩
]
private theorem ramsey22Paths4Part1_checked :
    ramseyCellCheck 17 (3/5) (39/10) (653/130) (⟨0, by decide⟩ : Fin 22) (349/150)
      ramsey22Paths4Part1 = true := by decide +kernel

private def ramsey22Paths4Part2 : List (RamseyCell 22) := [
  ⟨(739/140), [(⟨13, by decide⟩,10), (⟨7, by decide⟩,4), (⟨21, by decide⟩,22), (⟨16, by decide⟩,14), (⟨18, by decide⟩,17), (⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨12, by decide⟩,9), (⟨8, by decide⟩,5), (⟨11, by decide⟩,8), (⟨9, by decide⟩,6), (⟨10, by decide⟩,7), (⟨15, by decide⟩,13), (⟨19, by decide⟩,19), (⟨5, by decide⟩,3), (⟨1, by decide⟩,1), (⟨17, by decide⟩,16), (⟨3, by decide⟩,2), (⟨14, by decide⟩,12), (⟨20, by decide⟩,21), (⟨6, by decide⟩,4)]⟩,
  ⟨(113/20), [(⟨12, by decide⟩,9), (⟨19, by decide⟩,19), (⟨4, by decide⟩,2), (⟨8, by decide⟩,5), (⟨11, by decide⟩,8), (⟨15, by decide⟩,13), (⟨2, by decide⟩,1), (⟨9, by decide⟩,6), (⟨10, by decide⟩,7), (⟨17, by decide⟩,16), (⟨20, by decide⟩,21), (⟨5, by decide⟩,3), (⟨14, by decide⟩,12), (⟨21, by decide⟩,23), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨18, by decide⟩,18), (⟨16, by decide⟩,15), (⟨6, by decide⟩,4), (⟨13, by decide⟩,11), (⟨7, by decide⟩,5)]⟩,
  ⟨(23/4), [(⟨11, by decide⟩,8), (⟨8, by decide⟩,5), (⟨15, by decide⟩,13), (⟨4, by decide⟩,2), (⟨10, by decide⟩,7), (⟨9, by decide⟩,6), (⟨17, by decide⟩,16), (⟨2, by decide⟩,1), (⟨20, by decide⟩,21), (⟨14, by decide⟩,12), (⟨5, by decide⟩,3), (⟨21, by decide⟩,23), (⟨18, by decide⟩,18), (⟨1, by decide⟩,1), (⟨16, by decide⟩,15), (⟨3, by decide⟩,2), (⟨13, by decide⟩,11), (⟨6, by decide⟩,4), (⟨12, by decide⟩,10), (⟨7, by decide⟩,5), (⟨19, by decide⟩,20)]⟩,
  ⟨(731/120), [(⟨10, by decide⟩,7), (⟨9, by decide⟩,6), (⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨21, by decide⟩,23), (⟨14, by decide⟩,12), (⟨18, by decide⟩,18), (⟨5, by decide⟩,3), (⟨16, by decide⟩,15), (⟨13, by decide⟩,11), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨6, by decide⟩,4), (⟨19, by decide⟩,20), (⟨12, by decide⟩,10), (⟨7, by decide⟩,5), (⟨15, by decide⟩,14), (⟨17, by decide⟩,17), (⟨11, by decide⟩,9), (⟨20, by decide⟩,22), (⟨8, by decide⟩,6)]⟩,
  ⟨(809/130), [(⟨21, by decide⟩,23), (⟨4, by decide⟩,2), (⟨14, by decide⟩,12), (⟨2, by decide⟩,1), (⟨18, by decide⟩,18), (⟨16, by decide⟩,15), (⟨5, by decide⟩,3), (⟨13, by decide⟩,11), (⟨19, by decide⟩,20), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨12, by decide⟩,10), (⟨15, by decide⟩,14), (⟨17, by decide⟩,17), (⟨7, by decide⟩,5), (⟨20, by decide⟩,22), (⟨11, by decide⟩,9), (⟨8, by decide⟩,6), (⟨10, by decide⟩,8), (⟨9, by decide⟩,7)]⟩,
  ⟨(437/70), [(⟨16, by decide⟩,15), (⟨2, by decide⟩,1), (⟨13, by decide⟩,11), (⟨5, by decide⟩,3), (⟨19, by decide⟩,20), (⟨12, by decide⟩,10), (⟨6, by decide⟩,4), (⟨20, by decide⟩,22), (⟨15, by decide⟩,14), (⟨3, by decide⟩,2), (⟨17, by decide⟩,17), (⟨1, by decide⟩,1), (⟨11, by decide⟩,9), (⟨7, by decide⟩,5), (⟨21, by decide⟩,24), (⟨10, by decide⟩,8), (⟨8, by decide⟩,6), (⟨9, by decide⟩,7), (⟨14, by decide⟩,13), (⟨4, by decide⟩,3), (⟨18, by decide⟩,19)]⟩,
  ⟨(907/140), [(⟨16, by decide⟩,15), (⟨2, by decide⟩,1), (⟨13, by decide⟩,11), (⟨19, by decide⟩,20), (⟨5, by decide⟩,3), (⟨12, by decide⟩,10), (⟨6, by decide⟩,4), (⟨20, by decide⟩,22), (⟨15, by decide⟩,14), (⟨17, by decide⟩,17), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨11, by decide⟩,9), (⟨7, by decide⟩,5), (⟨21, by decide⟩,24), (⟨10, by decide⟩,8), (⟨8, by decide⟩,6), (⟨9, by decide⟩,7), (⟨14, by decide⟩,13), (⟨18, by decide⟩,19), (⟨4, by decide⟩,3)]⟩,
  ⟨(137/20), [(⟨2, by decide⟩,1), (⟨17, by decide⟩,17), (⟨15, by decide⟩,14), (⟨5, by decide⟩,3), (⟨21, by decide⟩,24), (⟨12, by decide⟩,10), (⟨6, by decide⟩,4), (⟨11, by decide⟩,9), (⟨18, by decide⟩,19), (⟨3, by decide⟩,2), (⟨7, by decide⟩,5), (⟨10, by decide⟩,8), (⟨14, by decide⟩,13), (⟨1, by decide⟩,1), (⟨8, by decide⟩,6), (⟨9, by decide⟩,7), (⟨16, by decide⟩,16), (⟨19, by decide⟩,21), (⟨4, by decide⟩,3), (⟨13, by decide⟩,12), (⟨20, by decide⟩,23)]⟩,
  ⟨(139/20), [(⟨2, by decide⟩,1), (⟨12, by decide⟩,10), (⟨5, by decide⟩,3), (⟨11, by decide⟩,9), (⟨18, by decide⟩,19), (⟨6, by decide⟩,4), (⟨14, by decide⟩,13), (⟨10, by decide⟩,8), (⟨7, by decide⟩,5), (⟨3, by decide⟩,2), (⟨16, by decide⟩,16), (⟨9, by decide⟩,7), (⟨8, by decide⟩,6), (⟨1, by decide⟩,1), (⟨19, by decide⟩,21), (⟨13, by decide⟩,12), (⟨20, by decide⟩,23), (⟨4, by decide⟩,3), (⟨17, by decide⟩,18), (⟨21, by decide⟩,25), (⟨15, by decide⟩,15)]⟩,
  ⟨(175/24), [(⟨2, by decide⟩,1), (⟨5, by decide⟩,3), (⟨18, by decide⟩,19), (⟨11, by decide⟩,9), (⟨6, by decide⟩,4), (⟨14, by decide⟩,13), (⟨10, by decide⟩,8), (⟨16, by decide⟩,16), (⟨7, by decide⟩,5), (⟨19, by decide⟩,21), (⟨9, by decide⟩,7), (⟨8, by decide⟩,6), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨20, by decide⟩,23), (⟨13, by decide⟩,12), (⟨21, by decide⟩,25), (⟨17, by decide⟩,18), (⟨4, by decide⟩,3), (⟨15, by decide⟩,15), (⟨12, by decide⟩,11)]⟩,
  ⟨(193/26), [(⟨2, by decide⟩,1), (⟨11, by decide⟩,9), (⟨14, by decide⟩,13), (⟨16, by decide⟩,16), (⟨6, by decide⟩,4), (⟨19, by decide⟩,21), (⟨10, by decide⟩,8), (⟨7, by decide⟩,5), (⟨9, by decide⟩,7), (⟨8, by decide⟩,6), (⟨20, by decide⟩,23), (⟨3, by decide⟩,2), (⟨21, by decide⟩,25), (⟨13, by decide⟩,12), (⟨1, by decide⟩,1), (⟨17, by decide⟩,18), (⟨15, by decide⟩,15), (⟨4, by decide⟩,3), (⟨12, by decide⟩,11), (⟨18, by decide⟩,20), (⟨5, by decide⟩,4)]⟩,
  ⟨(521/70), [(⟨10, by decide⟩,8), (⟨6, by decide⟩,4), (⟨20, by decide⟩,23), (⟨9, by decide⟩,7), (⟨7, by decide⟩,5), (⟨8, by decide⟩,6), (⟨21, by decide⟩,25), (⟨13, by decide⟩,12), (⟨3, by decide⟩,2), (⟨17, by decide⟩,18), (⟨15, by decide⟩,15), (⟨1, by decide⟩,1), (⟨12, by decide⟩,11), (⟨4, by decide⟩,3), (⟨18, by decide⟩,20), (⟨11, by decide⟩,10), (⟨5, by decide⟩,4), (⟨19, by decide⟩,22), (⟨14, by decide⟩,14), (⟨2, by decide⟩,2), (⟨16, by decide⟩,17)]⟩
]
private theorem ramsey22Paths4Part2_checked :
    ramseyCellCheck 17 (3/5) (39/10) (521/70) (⟨0, by decide⟩ : Fin 22) (653/130)
      ramsey22Paths4Part2 = true := by decide +kernel

private def ramsey22Paths4Part3 : List (RamseyCell 22) := [
  ⟨(215/28), [(⟨10, by decide⟩,8), (⟨6, by decide⟩,4), (⟨20, by decide⟩,23), (⟨9, by decide⟩,7), (⟨7, by decide⟩,5), (⟨8, by decide⟩,6), (⟨21, by decide⟩,25), (⟨13, by decide⟩,12), (⟨17, by decide⟩,18), (⟨3, by decide⟩,2), (⟨15, by decide⟩,15), (⟨1, by decide⟩,1), (⟨12, by decide⟩,11), (⟨18, by decide⟩,20), (⟨4, by decide⟩,3), (⟨11, by decide⟩,10), (⟨5, by decide⟩,4), (⟨19, by decide⟩,22), (⟨14, by decide⟩,14), (⟨16, by decide⟩,17), (⟨2, by decide⟩,2)]⟩,
  ⟨(1283/160), [(⟨7, by decide⟩,5), (⟨8, by decide⟩,6), (⟨15, by decide⟩,15), (⟨18, by decide⟩,20), (⟨3, by decide⟩,2), (⟨12, by decide⟩,11), (⟨19, by decide⟩,22), (⟨1, by decide⟩,1), (⟨16, by decide⟩,17), (⟨4, by decide⟩,3), (⟨14, by decide⟩,14), (⟨20, by decide⟩,24), (⟨11, by decide⟩,10), (⟨21, by decide⟩,26), (⟨5, by decide⟩,4), (⟨10, by decide⟩,9), (⟨17, by decide⟩,19), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨9, by decide⟩,8), (⟨13, by decide⟩,13)]⟩,
  ⟨(163/20), [(⟨18, by decide⟩,20), (⟨12, by decide⟩,11), (⟨3, by decide⟩,2), (⟨19, by decide⟩,22), (⟨16, by decide⟩,17), (⟨20, by decide⟩,24), (⟨14, by decide⟩,14), (⟨1, by decide⟩,1), (⟨21, by decide⟩,26), (⟨11, by decide⟩,10), (⟨4, by decide⟩,3), (⟨10, by decide⟩,9), (⟨5, by decide⟩,4), (⟨17, by decide⟩,19), (⟨9, by decide⟩,8), (⟨6, by decide⟩,5), (⟨13, by decide⟩,13), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨7, by decide⟩,6), (⟨15, by decide⟩,16)]⟩,
  ⟨(849/100), [(⟨19, by decide⟩,22), (⟨12, by decide⟩,11), (⟨20, by decide⟩,24), (⟨16, by decide⟩,17), (⟨3, by decide⟩,2), (⟨21, by decide⟩,26), (⟨14, by decide⟩,14), (⟨11, by decide⟩,10), (⟨1, by decide⟩,1), (⟨4, by decide⟩,3), (⟨17, by decide⟩,19), (⟨10, by decide⟩,9), (⟨5, by decide⟩,4), (⟨13, by decide⟩,13), (⟨9, by decide⟩,8), (⟨15, by decide⟩,16), (⟨6, by decide⟩,5), (⟨18, by decide⟩,21), (⟨8, by decide⟩,7), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2)]⟩,
  ⟨(1121/130), [(⟨20, by decide⟩,24), (⟨16, by decide⟩,17), (⟨21, by decide⟩,26), (⟨14, by decide⟩,14), (⟨3, by decide⟩,2), (⟨11, by decide⟩,10), (⟨17, by decide⟩,19), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨10, by decide⟩,9), (⟨13, by decide⟩,13), (⟨5, by decide⟩,4), (⟨15, by decide⟩,16), (⟨18, by decide⟩,21), (⟨9, by decide⟩,8), (⟨6, by decide⟩,5), (⟨8, by decide⟩,7), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨19, by decide⟩,23), (⟨12, by decide⟩,12)]⟩,
  ⟨(121/14), [(⟨11, by decide⟩,10), (⟨3, by decide⟩,2), (⟨17, by decide⟩,19), (⟨10, by decide⟩,9), (⟨4, by decide⟩,3), (⟨18, by decide⟩,21), (⟨13, by decide⟩,13), (⟨1, by decide⟩,1), (⟨15, by decide⟩,16), (⟨9, by decide⟩,8), (⟨5, by decide⟩,4), (⟨19, by decide⟩,23), (⟨8, by decide⟩,7), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨20, by decide⟩,25), (⟨21, by decide⟩,27), (⟨12, by decide⟩,12), (⟨2, by decide⟩,2), (⟨16, by decide⟩,18), (⟨14, by decide⟩,15)]⟩,
  ⟨(1243/140), [(⟨11, by decide⟩,10), (⟨17, by decide⟩,19), (⟨3, by decide⟩,2), (⟨10, by decide⟩,9), (⟨4, by decide⟩,3), (⟨18, by decide⟩,21), (⟨13, by decide⟩,13), (⟨15, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,8), (⟨5, by decide⟩,4), (⟨19, by decide⟩,23), (⟨8, by decide⟩,7), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨20, by decide⟩,25), (⟨21, by decide⟩,27), (⟨12, by decide⟩,12), (⟨16, by decide⟩,18), (⟨2, by decide⟩,2), (⟨14, by decide⟩,15)]⟩,
  ⟨(1569/170), [(⟨15, by decide⟩,16), (⟨3, by decide⟩,2), (⟨13, by decide⟩,13), (⟨10, by decide⟩,9), (⟨19, by decide⟩,23), (⟨20, by decide⟩,25), (⟨21, by decide⟩,27), (⟨4, by decide⟩,3), (⟨9, by decide⟩,8), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨16, by decide⟩,18), (⟨8, by decide⟩,7), (⟨12, by decide⟩,12), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨14, by decide⟩,15), (⟨17, by decide⟩,20), (⟨2, by decide⟩,2), (⟨11, by decide⟩,11), (⟨18, by decide⟩,22)]⟩,
  ⟨(289/30), [(⟨3, by decide⟩,2), (⟨16, by decide⟩,18), (⟨9, by decide⟩,8), (⟨4, by decide⟩,3), (⟨12, by decide⟩,12), (⟨8, by decide⟩,7), (⟨5, by decide⟩,4), (⟨14, by decide⟩,15), (⟨7, by decide⟩,6), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨17, by decide⟩,20), (⟨18, by decide⟩,22), (⟨11, by decide⟩,11), (⟨2, by decide⟩,2), (⟨19, by decide⟩,24), (⟨15, by decide⟩,17), (⟨20, by decide⟩,26), (⟨21, by decide⟩,28), (⟨13, by decide⟩,14), (⟨10, by decide⟩,10)]⟩,
  ⟨(689/70), [(⟨8, by decide⟩,7), (⟨4, by decide⟩,3), (⟨18, by decide⟩,22), (⟨7, by decide⟩,6), (⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨19, by decide⟩,24), (⟨21, by decide⟩,28), (⟨20, by decide⟩,26), (⟨11, by decide⟩,11), (⟨1, by decide⟩,1), (⟨15, by decide⟩,17), (⟨13, by decide⟩,14), (⟨10, by decide⟩,10), (⟨2, by decide⟩,2), (⟨16, by decide⟩,19), (⟨9, by decide⟩,9), (⟨3, by decide⟩,3), (⟨17, by decide⟩,21), (⟨12, by decide⟩,13), (⟨14, by decide⟩,16)]⟩,
  ⟨(283/28), [(⟨8, by decide⟩,7), (⟨18, by decide⟩,22), (⟨4, by decide⟩,3), (⟨7, by decide⟩,6), (⟨19, by decide⟩,24), (⟨5, by decide⟩,4), (⟨21, by decide⟩,28), (⟨6, by decide⟩,5), (⟨20, by decide⟩,26), (⟨11, by decide⟩,11), (⟨15, by decide⟩,17), (⟨1, by decide⟩,1), (⟨13, by decide⟩,14), (⟨10, by decide⟩,10), (⟨16, by decide⟩,19), (⟨2, by decide⟩,2), (⟨9, by decide⟩,9), (⟨17, by decide⟩,21), (⟨12, by decide⟩,13), (⟨14, by decide⟩,16), (⟨3, by decide⟩,3)]⟩,
  ⟨(1773/170), [(⟨4, by decide⟩,3), (⟨15, by decide⟩,17), (⟨7, by decide⟩,6), (⟨11, by decide⟩,11), (⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨13, by decide⟩,14), (⟨16, by decide⟩,19), (⟨1, by decide⟩,1), (⟨10, by decide⟩,10), (⟨17, by decide⟩,21), (⟨14, by decide⟩,16), (⟨2, by decide⟩,2), (⟨12, by decide⟩,13), (⟨9, by decide⟩,9), (⟨18, by decide⟩,23), (⟨21, by decide⟩,29), (⟨19, by decide⟩,25), (⟨20, by decide⟩,27), (⟨3, by decide⟩,3), (⟨8, by decide⟩,8)]⟩
]
private theorem ramsey22Paths4Part3_checked :
    ramseyCellCheck 17 (3/5) (39/10) (1773/170) (⟨0, by decide⟩ : Fin 22) (521/70)
      ramsey22Paths4Part3 = true := by decide +kernel

private def ramsey22Paths4Part4 : List (RamseyCell 22) := [
  ⟨(65/6), [(⟨5, by decide⟩,4), (⟨16, by decide⟩,19), (⟨17, by decide⟩,21), (⟨10, by decide⟩,10), (⟨1, by decide⟩,1), (⟨18, by decide⟩,23), (⟨14, by decide⟩,16), (⟨21, by decide⟩,29), (⟨19, by decide⟩,25), (⟨20, by decide⟩,27), (⟨12, by decide⟩,13), (⟨9, by decide⟩,9), (⟨2, by decide⟩,2), (⟨15, by decide⟩,18), (⟨8, by decide⟩,8), (⟨3, by decide⟩,3), (⟨11, by decide⟩,12), (⟨7, by decide⟩,7), (⟨4, by decide⟩,4), (⟨13, by decide⟩,15), (⟨6, by decide⟩,6)]⟩,
  ⟨(773/70), [(⟨14, by decide⟩,16), (⟨12, by decide⟩,13), (⟨9, by decide⟩,9), (⟨1, by decide⟩,1), (⟨15, by decide⟩,18), (⟨8, by decide⟩,8), (⟨2, by decide⟩,2), (⟨16, by decide⟩,20), (⟨11, by decide⟩,12), (⟨13, by decide⟩,15), (⟨7, by decide⟩,7), (⟨3, by decide⟩,3), (⟨17, by decide⟩,22), (⟨21, by decide⟩,30), (⟨6, by decide⟩,6), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨18, by decide⟩,24), (⟨20, by decide⟩,28), (⟨19, by decide⟩,26), (⟨10, by decide⟩,11)]⟩,
  ⟨(563/50), [(⟨12, by decide⟩,13), (⟨9, by decide⟩,9), (⟨15, by decide⟩,18), (⟨1, by decide⟩,1), (⟨8, by decide⟩,8), (⟨2, by decide⟩,2), (⟨16, by decide⟩,20), (⟨11, by decide⟩,12), (⟨13, by decide⟩,15), (⟨7, by decide⟩,7), (⟨3, by decide⟩,3), (⟨17, by decide⟩,22), (⟨21, by decide⟩,30), (⟨6, by decide⟩,6), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨18, by decide⟩,24), (⟨20, by decide⟩,28), (⟨19, by decide⟩,26), (⟨10, by decide⟩,11), (⟨14, by decide⟩,17)]⟩,
  ⟨(1977/170), [(⟨9, by decide⟩,9), (⟨16, by decide⟩,20), (⟨13, by decide⟩,15), (⟨21, by decide⟩,30), (⟨1, by decide⟩,1), (⟨11, by decide⟩,12), (⟨17, by decide⟩,22), (⟨8, by decide⟩,8), (⟨20, by decide⟩,28), (⟨18, by decide⟩,24), (⟨19, by decide⟩,26), (⟨2, by decide⟩,2), (⟨7, by decide⟩,7), (⟨14, by decide⟩,17), (⟨3, by decide⟩,3), (⟨6, by decide⟩,6), (⟨10, by decide⟩,11), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨12, by decide⟩,14), (⟨15, by decide⟩,19)]⟩,
  ⟨(361/30), [(⟨17, by decide⟩,22), (⟨13, by decide⟩,15), (⟨20, by decide⟩,28), (⟨18, by decide⟩,24), (⟨19, by decide⟩,26), (⟨11, by decide⟩,12), (⟨8, by decide⟩,8), (⟨1, by decide⟩,1), (⟨14, by decide⟩,17), (⟨7, by decide⟩,7), (⟨2, by decide⟩,2), (⟨10, by decide⟩,11), (⟨6, by decide⟩,6), (⟨3, by decide⟩,3), (⟨12, by decide⟩,14), (⟨5, by decide⟩,5), (⟨4, by decide⟩,4), (⟨15, by decide⟩,19), (⟨16, by decide⟩,21), (⟨21, by decide⟩,31), (⟨9, by decide⟩,10)]⟩,
  ⟨(857/70), [(⟨14, by decide⟩,17), (⟨7, by decide⟩,7), (⟨1, by decide⟩,1), (⟨15, by decide⟩,19), (⟨10, by decide⟩,11), (⟨12, by decide⟩,14), (⟨21, by decide⟩,31), (⟨6, by decide⟩,6), (⟨2, by decide⟩,2), (⟨16, by decide⟩,21), (⟨20, by decide⟩,29), (⟨5, by decide⟩,5), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨17, by decide⟩,23), (⟨19, by decide⟩,27), (⟨18, by decide⟩,25), (⟨9, by decide⟩,10), (⟨13, by decide⟩,16), (⟨11, by decide⟩,13), (⟨8, by decide⟩,9)]⟩,
  ⟨(1859/150), [(⟨7, by decide⟩,7), (⟨1, by decide⟩,1), (⟨15, by decide⟩,19), (⟨10, by decide⟩,11), (⟨12, by decide⟩,14), (⟨21, by decide⟩,31), (⟨6, by decide⟩,6), (⟨2, by decide⟩,2), (⟨16, by decide⟩,21), (⟨20, by decide⟩,29), (⟨5, by decide⟩,5), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨17, by decide⟩,23), (⟨19, by decide⟩,27), (⟨18, by decide⟩,25), (⟨9, by decide⟩,10), (⟨13, by decide⟩,16), (⟨11, by decide⟩,13), (⟨8, by decide⟩,9), (⟨14, by decide⟩,18)]⟩,
  ⟨(1919/150), [(⟨12, by decide⟩,14), (⟨10, by decide⟩,11), (⟨20, by decide⟩,29), (⟨7, by decide⟩,7), (⟨16, by decide⟩,21), (⟨19, by decide⟩,27), (⟨17, by decide⟩,23), (⟨1, by decide⟩,1), (⟨18, by decide⟩,25), (⟨6, by decide⟩,6), (⟨2, by decide⟩,2), (⟨13, by decide⟩,16), (⟨5, by decide⟩,5), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨9, by decide⟩,10), (⟨11, by decide⟩,13), (⟨14, by decide⟩,18), (⟨8, by decide⟩,9), (⟨21, by decide⟩,32), (⟨15, by decide⟩,20)]⟩,
  ⟨(1687/130), [(⟨6, by decide⟩,6), (⟨1, by decide⟩,1), (⟨13, by decide⟩,16), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨9, by decide⟩,10), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨11, by decide⟩,13), (⟨14, by decide⟩,18), (⟨21, by decide⟩,32), (⟨8, by decide⟩,9), (⟨15, by decide⟩,20), (⟨20, by decide⟩,30), (⟨12, by decide⟩,15), (⟨16, by decide⟩,22), (⟨10, by decide⟩,12), (⟨19, by decide⟩,28), (⟨17, by decide⟩,24), (⟨7, by decide⟩,8), (⟨18, by decide⟩,26)]⟩,
  ⟨(1607/120), [(⟨6, by decide⟩,6), (⟨1, by decide⟩,1), (⟨9, by decide⟩,10), (⟨21, by decide⟩,32), (⟨11, by decide⟩,13), (⟨5, by decide⟩,5), (⟨14, by decide⟩,18), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨20, by decide⟩,30), (⟨15, by decide⟩,20), (⟨8, by decide⟩,9), (⟨19, by decide⟩,28), (⟨16, by decide⟩,22), (⟨12, by decide⟩,15), (⟨18, by decide⟩,26), (⟨17, by decide⟩,24), (⟨10, by decide⟩,12), (⟨7, by decide⟩,8), (⟨13, by decide⟩,17)]⟩,
  ⟨(2029/150), [(⟨14, by decide⟩,18), (⟨9, by decide⟩,10), (⟨11, by decide⟩,13), (⟨20, by decide⟩,30), (⟨5, by decide⟩,5), (⟨1, by decide⟩,1), (⟨15, by decide⟩,20), (⟨19, by decide⟩,28), (⟨4, by decide⟩,4), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨16, by decide⟩,22), (⟨18, by decide⟩,26), (⟨17, by decide⟩,24), (⟨8, by decide⟩,9), (⟨12, by decide⟩,15), (⟨10, by decide⟩,12), (⟨7, by decide⟩,8), (⟨13, by decide⟩,17), (⟨21, by decide⟩,33), (⟨6, by decide⟩,7)]⟩,
  ⟨(949/70), [(⟨15, by decide⟩,20), (⟨5, by decide⟩,5), (⟨19, by decide⟩,28), (⟨1, by decide⟩,1), (⟨16, by decide⟩,22), (⟨4, by decide⟩,4), (⟨18, by decide⟩,26), (⟨2, by decide⟩,2), (⟨17, by decide⟩,24), (⟨3, by decide⟩,3), (⟨12, by decide⟩,15), (⟨8, by decide⟩,9), (⟨10, by decide⟩,12), (⟨13, by decide⟩,17), (⟨7, by decide⟩,8), (⟨21, by decide⟩,33), (⟨14, by decide⟩,19), (⟨6, by decide⟩,7), (⟨11, by decide⟩,14), (⟨9, by decide⟩,11), (⟨20, by decide⟩,31)]⟩
]
private theorem ramsey22Paths4Part4_checked :
    ramseyCellCheck 17 (3/5) (39/10) (949/70) (⟨0, by decide⟩ : Fin 22) (1773/170)
      ramsey22Paths4Part4 = true := by decide +kernel

private def ramsey22Paths4Part5 : List (RamseyCell 22) := [
  ⟨(1933/140), [(⟨15, by decide⟩,20), (⟨19, by decide⟩,28), (⟨5, by decide⟩,5), (⟨1, by decide⟩,1), (⟨16, by decide⟩,22), (⟨18, by decide⟩,26), (⟨17, by decide⟩,24), (⟨4, by decide⟩,4), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨12, by decide⟩,15), (⟨8, by decide⟩,9), (⟨10, by decide⟩,12), (⟨13, by decide⟩,17), (⟨21, by decide⟩,33), (⟨7, by decide⟩,8), (⟨14, by decide⟩,19), (⟨20, by decide⟩,31), (⟨6, by decide⟩,7), (⟨11, by decide⟩,14), (⟨9, by decide⟩,11)]⟩,
  ⟨(1843/130), [(⟨12, by decide⟩,15), (⟨21, by decide⟩,33), (⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨8, by decide⟩,9), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨10, by decide⟩,12), (⟨13, by decide⟩,17), (⟨20, by decide⟩,31), (⟨7, by decide⟩,8), (⟨14, by decide⟩,19), (⟨19, by decide⟩,29), (⟨11, by decide⟩,14), (⟨15, by decide⟩,21), (⟨9, by decide⟩,11), (⟨18, by decide⟩,27), (⟨16, by decide⟩,23), (⟨17, by decide⟩,25), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6)]⟩,
  ⟨(1751/120), [(⟨8, by decide⟩,9), (⟨10, by decide⟩,12), (⟨4, by decide⟩,4), (⟨20, by decide⟩,31), (⟨13, by decide⟩,17), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨19, by decide⟩,29), (⟨14, by decide⟩,19), (⟨7, by decide⟩,8), (⟨18, by decide⟩,27), (⟨15, by decide⟩,21), (⟨11, by decide⟩,14), (⟨17, by decide⟩,25), (⟨16, by decide⟩,23), (⟨9, by decide⟩,11), (⟨6, by decide⟩,7), (⟨21, by decide⟩,34), (⟨12, by decide⟩,16), (⟨5, by decide⟩,6)]⟩,
  ⟨(1033/70), [(⟨15, by decide⟩,21), (⟨3, by decide⟩,3), (⟨17, by decide⟩,25), (⟨1, by decide⟩,1), (⟨16, by decide⟩,23), (⟨2, by decide⟩,2), (⟨11, by decide⟩,14), (⟨7, by decide⟩,8), (⟨21, by decide⟩,34), (⟨9, by decide⟩,11), (⟨12, by decide⟩,16), (⟨6, by decide⟩,7), (⟨20, by decide⟩,32), (⟨13, by decide⟩,18), (⟨5, by decide⟩,6), (⟨10, by decide⟩,13), (⟨8, by decide⟩,10), (⟨19, by decide⟩,30), (⟨14, by decide⟩,20), (⟨4, by decide⟩,5), (⟨18, by decide⟩,28)]⟩,
  ⟨(2101/140), [(⟨15, by decide⟩,21), (⟨17, by decide⟩,25), (⟨16, by decide⟩,23), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,14), (⟨21, by decide⟩,34), (⟨7, by decide⟩,8), (⟨9, by decide⟩,11), (⟨12, by decide⟩,16), (⟨20, by decide⟩,32), (⟨6, by decide⟩,7), (⟨13, by decide⟩,18), (⟨19, by decide⟩,30), (⟨5, by decide⟩,6), (⟨10, by decide⟩,13), (⟨8, by decide⟩,10), (⟨14, by decide⟩,20), (⟨18, by decide⟩,28), (⟨4, by decide⟩,5)]⟩,
  ⟨(1999/130), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,11), (⟨12, by decide⟩,16), (⟨19, by decide⟩,30), (⟨6, by decide⟩,7), (⟨13, by decide⟩,18), (⟨18, by decide⟩,28), (⟨10, by decide⟩,13), (⟨14, by decide⟩,20), (⟨17, by decide⟩,26), (⟨8, by decide⟩,10), (⟨15, by decide⟩,22), (⟨21, by decide⟩,35), (⟨16, by decide⟩,24), (⟨5, by decide⟩,6), (⟨4, by decide⟩,5), (⟨11, by decide⟩,15), (⟨20, by decide⟩,33), (⟨3, by decide⟩,4), (⟨7, by decide⟩,9)]⟩,
  ⟨(95/6), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,28), (⟨13, by decide⟩,18), (⟨21, by decide⟩,35), (⟨17, by decide⟩,26), (⟨6, by decide⟩,7), (⟨14, by decide⟩,20), (⟨10, by decide⟩,13), (⟨16, by decide⟩,24), (⟨15, by decide⟩,22), (⟨8, by decide⟩,10), (⟨5, by decide⟩,6), (⟨20, by decide⟩,33), (⟨11, by decide⟩,15), (⟨4, by decide⟩,5), (⟨7, by decide⟩,9), (⟨19, by decide⟩,31), (⟨9, by decide⟩,12), (⟨12, by decide⟩,17), (⟨3, by decide⟩,4)]⟩,
  ⟨(1117/70), [(⟨15, by decide⟩,22), (⟨1, by decide⟩,1), (⟨10, by decide⟩,13), (⟨6, by decide⟩,7), (⟨20, by decide⟩,33), (⟨8, by decide⟩,10), (⟨11, by decide⟩,15), (⟨5, by decide⟩,6), (⟨19, by decide⟩,31), (⟨12, by decide⟩,17), (⟨4, by decide⟩,5), (⟨9, by decide⟩,12), (⟨7, by decide⟩,9), (⟨18, by decide⟩,29), (⟨21, by decide⟩,36), (⟨13, by decide⟩,19), (⟨3, by decide⟩,4), (⟨17, by decide⟩,27), (⟨14, by decide⟩,21), (⟨2, by decide⟩,3), (⟨16, by decide⟩,25)]⟩,
  ⟨(2269/140), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,13), (⟨20, by decide⟩,33), (⟨6, by decide⟩,7), (⟨8, by decide⟩,10), (⟨11, by decide⟩,15), (⟨19, by decide⟩,31), (⟨5, by decide⟩,6), (⟨12, by decide⟩,17), (⟨18, by decide⟩,29), (⟨4, by decide⟩,5), (⟨9, by decide⟩,12), (⟨7, by decide⟩,9), (⟨21, by decide⟩,36), (⟨13, by decide⟩,19), (⟨17, by decide⟩,27), (⟨3, by decide⟩,4), (⟨14, by decide⟩,21), (⟨16, by decide⟩,25), (⟨15, by decide⟩,23), (⟨2, by decide⟩,3)]⟩,
  ⟨(431/26), [(⟨8, by decide⟩,10), (⟨11, by decide⟩,15), (⟨21, by decide⟩,36), (⟨18, by decide⟩,29), (⟨5, by decide⟩,6), (⟨12, by decide⟩,17), (⟨17, by decide⟩,27), (⟨9, by decide⟩,12), (⟨13, by decide⟩,19), (⟨7, by decide⟩,9), (⟨16, by decide⟩,25), (⟨14, by decide⟩,21), (⟨20, by decide⟩,34), (⟨15, by decide⟩,23), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4), (⟨10, by decide⟩,14), (⟨19, by decide⟩,32), (⟨2, by decide⟩,3), (⟨6, by decide⟩,8), (⟨1, by decide⟩,2)]⟩,
  ⟨(2539/150), [(⟨17, by decide⟩,27), (⟨12, by decide⟩,17), (⟨5, by decide⟩,6), (⟨20, by decide⟩,34), (⟨16, by decide⟩,25), (⟨13, by decide⟩,19), (⟨9, by decide⟩,12), (⟨15, by decide⟩,23), (⟨14, by decide⟩,21), (⟨7, by decide⟩,9), (⟨4, by decide⟩,5), (⟨19, by decide⟩,32), (⟨10, by decide⟩,14), (⟨3, by decide⟩,4), (⟨21, by decide⟩,37), (⟨6, by decide⟩,8), (⟨8, by decide⟩,11), (⟨2, by decide⟩,3), (⟨18, by decide⟩,30), (⟨11, by decide⟩,16), (⟨1, by decide⟩,2)]⟩,
  ⟨17, [(⟨12, by decide⟩,17), (⟨20, by decide⟩,34), (⟨16, by decide⟩,25), (⟨13, by decide⟩,19), (⟨5, by decide⟩,6), (⟨15, by decide⟩,23), (⟨14, by decide⟩,21), (⟨9, by decide⟩,12), (⟨7, by decide⟩,9), (⟨19, by decide⟩,32), (⟨4, by decide⟩,5), (⟨10, by decide⟩,14), (⟨21, by decide⟩,37), (⟨18, by decide⟩,30), (⟨3, by decide⟩,4), (⟨6, by decide⟩,8), (⟨8, by decide⟩,11), (⟨11, by decide⟩,16), (⟨2, by decide⟩,3), (⟨17, by decide⟩,28), (⟨1, by decide⟩,2)]⟩
]
private theorem ramsey22Paths4Part5_checked :
    ramseyCellCheck 17 (3/5) (39/10) 17 (⟨0, by decide⟩ : Fin 22) (949/70)
      ramsey22Paths4Part5 = true := by decide +kernel

private def ramsey22Join4Part0 := ramsey22Paths4Part0 ++ ramsey22Paths4Part1
private theorem ramsey22Join4Part0_checked :
    ramseyCellCheck 17 (3/5) (39/10) (653/130) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join4Part0 = true := ramseyCellCheck_append ramsey22Paths4Part0_checked ramsey22Paths4Part1_checked

private def ramsey22Join4Part1 := ramsey22Paths4Part2 ++ ramsey22Paths4Part3
private theorem ramsey22Join4Part1_checked :
    ramseyCellCheck 17 (3/5) (39/10) (1773/170) (⟨0, by decide⟩ : Fin 22) (653/130)
      ramsey22Join4Part1 = true := ramseyCellCheck_append ramsey22Paths4Part2_checked ramsey22Paths4Part3_checked

private def ramsey22Join4Part2 := ramsey22Paths4Part4 ++ ramsey22Paths4Part5
private theorem ramsey22Join4Part2_checked :
    ramseyCellCheck 17 (3/5) (39/10) 17 (⟨0, by decide⟩ : Fin 22) (1773/170)
      ramsey22Join4Part2 = true := ramseyCellCheck_append ramsey22Paths4Part4_checked ramsey22Paths4Part5_checked

private def ramsey22Join4Part3 := ramsey22Join4Part0 ++ ramsey22Join4Part1
private theorem ramsey22Join4Part3_checked :
    ramseyCellCheck 17 (3/5) (39/10) (1773/170) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join4Part3 = true := ramseyCellCheck_append ramsey22Join4Part0_checked ramsey22Join4Part1_checked

private def ramsey22Join4Part4 := ramsey22Join4Part3 ++ ramsey22Join4Part2
private theorem ramsey22Join4Part4_checked :
    ramseyCellCheck 17 (3/5) (39/10) 17 (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join4Part4 = true := ramseyCellCheck_append ramsey22Join4Part3_checked ramsey22Join4Part2_checked

private theorem ramsey22Row4 : ramseyMaxGap 17 22 (3/5) = (39/10) := by
  apply le_antisymm
  · have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramsey22Join4Part4_checked
    have h := ramseyBound_of_numericCover 17 (3/5) (39/10) 22 (by norm_num)
      (by decide) (by norm_num) hcover
    norm_num at h
    exact h
  · apply ramsey22Witness (p := 17) (q := (3/5)) (beta := (1117/70))
      (left := (101/14)) (right := (389/35)) <;> try norm_num
    intro k
    fin_cases k
    · exact ⟨0, by norm_num [ramseyLiftValue]⟩
    · exact ⟨1, by norm_num [ramseyLiftValue]⟩
    · exact ⟨3, by norm_num [ramseyLiftValue]⟩
    · exact ⟨4, by norm_num [ramseyLiftValue]⟩
    · exact ⟨5, by norm_num [ramseyLiftValue]⟩
    · exact ⟨6, by norm_num [ramseyLiftValue]⟩
    · exact ⟨7, by norm_num [ramseyLiftValue]⟩
    · exact ⟨9, by norm_num [ramseyLiftValue]⟩
    · exact ⟨10, by norm_num [ramseyLiftValue]⟩
    · exact ⟨12, by norm_num [ramseyLiftValue]⟩
    · exact ⟨13, by norm_num [ramseyLiftValue]⟩
    · exact ⟨15, by norm_num [ramseyLiftValue]⟩
    · exact ⟨17, by norm_num [ramseyLiftValue]⟩
    · exact ⟨19, by norm_num [ramseyLiftValue]⟩
    · exact ⟨21, by norm_num [ramseyLiftValue]⟩
    · exact ⟨23, by norm_num [ramseyLiftValue]⟩
    · exact ⟨25, by norm_num [ramseyLiftValue]⟩
    · exact ⟨27, by norm_num [ramseyLiftValue]⟩
    · exact ⟨29, by norm_num [ramseyLiftValue]⟩
    · exact ⟨31, by norm_num [ramseyLiftValue]⟩
    · exact ⟨33, by norm_num [ramseyLiftValue]⟩
    · exact ⟨36, by norm_num [ramseyLiftValue]⟩

private def ramsey22Paths5Part0 : List (RamseyCell 22) := [
  ⟨(2/3), [(⟨2, by decide⟩,1), (⟨16, by decide⟩,62), (⟨17, by decide⟩,70), (⟨13, by decide⟩,41), (⟨4, by decide⟩,4), (⟨7, by decide⟩,12), (⟨12, by decide⟩,35), (⟨6, by decide⟩,9), (⟨20, by decide⟩,97), (⟨21, by decide⟩,107), (⟨9, by decide⟩,20), (⟨8, by decide⟩,16), (⟨15, by decide⟩,55), (⟨14, by decide⟩,48), (⟨18, by decide⟩,79), (⟨19, by decide⟩,88), (⟨11, by decide⟩,30), (⟨1, by decide⟩,1), (⟨10, by decide⟩,25), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7)]⟩,
  ⟨(17/14), [(⟨4, by decide⟩,4), (⟨6, by decide⟩,9), (⟨9, by decide⟩,20), (⟨15, by decide⟩,55), (⟨18, by decide⟩,79), (⟨14, by decide⟩,48), (⟨19, by decide⟩,88), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨16, by decide⟩,63), (⟨1, by decide⟩,1), (⟨17, by decide⟩,71), (⟨3, by decide⟩,3), (⟨5, by decide⟩,7), (⟨13, by decide⟩,42), (⟨20, by decide⟩,98), (⟨12, by decide⟩,36), (⟨21, by decide⟩,108), (⟨7, by decide⟩,13), (⟨2, by decide⟩,2)]⟩,
  ⟨(25/13), [(⟨6, by decide⟩,9), (⟨8, by decide⟩,16), (⟨11, by decide⟩,30), (⟨10, by decide⟩,25), (⟨17, by decide⟩,71), (⟨16, by decide⟩,63), (⟨20, by decide⟩,98), (⟨21, by decide⟩,108), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨18, by decide⟩,80), (⟨19, by decide⟩,89), (⟨15, by decide⟩,56), (⟨2, by decide⟩,2), (⟨4, by decide⟩,5), (⟨14, by decide⟩,49), (⟨9, by decide⟩,21)]⟩,
  ⟨(33/13), [(⟨17, by decide⟩,71), (⟨21, by decide⟩,108), (⟨16, by decide⟩,63), (⟨10, by decide⟩,25), (⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨5, by decide⟩,7), (⟨3, by decide⟩,3), (⟨7, by decide⟩,13), (⟨14, by decide⟩,49), (⟨1, by decide⟩,1), (⟨9, by decide⟩,21), (⟨4, by decide⟩,5), (⟨6, by decide⟩,10), (⟨2, by decide⟩,2), (⟨8, by decide⟩,17), (⟨20, by decide⟩,99), (⟨11, by decide⟩,31)]⟩,
  ⟨3, [(⟨13, by decide⟩,42), (⟨12, by decide⟩,36), (⟨19, by decide⟩,89), (⟨18, by decide⟩,80), (⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨5, by decide⟩,7), (⟨7, by decide⟩,13), (⟨3, by decide⟩,3), (⟨9, by decide⟩,21), (⟨1, by decide⟩,1), (⟨20, by decide⟩,99), (⟨21, by decide⟩,109), (⟨17, by decide⟩,72), (⟨6, by decide⟩,10), (⟨4, by decide⟩,5), (⟨16, by decide⟩,64), (⟨11, by decide⟩,31), (⟨8, by decide⟩,17), (⟨2, by decide⟩,2), (⟨10, by decide⟩,26)]⟩,
  ⟨(7/2), [(⟨15, by decide⟩,56), (⟨14, by decide⟩,49), (⟨21, by decide⟩,109), (⟨20, by decide⟩,99), (⟨17, by decide⟩,72), (⟨7, by decide⟩,13), (⟨5, by decide⟩,7), (⟨9, by decide⟩,21), (⟨16, by decide⟩,64), (⟨3, by decide⟩,3), (⟨11, by decide⟩,31), (⟨1, by decide⟩,1), (⟨6, by decide⟩,10), (⟨8, by decide⟩,17), (⟨4, by decide⟩,5), (⟨10, by decide⟩,26), (⟨13, by decide⟩,43), (⟨2, by decide⟩,2), (⟨19, by decide⟩,90), (⟨18, by decide⟩,81), (⟨12, by decide⟩,37)]⟩,
  ⟨(55/14), [(⟨21, by decide⟩,109), (⟨20, by decide⟩,99), (⟨17, by decide⟩,72), (⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨5, by decide⟩,7), (⟨11, by decide⟩,31), (⟨3, by decide⟩,3), (⟨19, by decide⟩,90), (⟨8, by decide⟩,17), (⟨6, by decide⟩,10), (⟨18, by decide⟩,81), (⟨13, by decide⟩,43), (⟨1, by decide⟩,1), (⟨10, by decide⟩,26), (⟨4, by decide⟩,5), (⟨12, by decide⟩,37), (⟨2, by decide⟩,2), (⟨15, by decide⟩,57), (⟨14, by decide⟩,50)]⟩,
  ⟨4, [(⟨16, by decide⟩,64), (⟨7, by decide⟩,13), (⟨9, by decide⟩,21), (⟨5, by decide⟩,7), (⟨11, by decide⟩,31), (⟨19, by decide⟩,90), (⟨18, by decide⟩,81), (⟨3, by decide⟩,3), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨6, by decide⟩,10), (⟨10, by decide⟩,26), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨12, by decide⟩,37), (⟨15, by decide⟩,57), (⟨2, by decide⟩,2), (⟨21, by decide⟩,110), (⟨20, by decide⟩,100), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73)]⟩,
  ⟨(35/8), [(⟨9, by decide⟩,21), (⟨7, by decide⟩,13), (⟨19, by decide⟩,90), (⟨11, by decide⟩,31), (⟨5, by decide⟩,7), (⟨18, by decide⟩,81), (⟨13, by decide⟩,43), (⟨3, by decide⟩,3), (⟨8, by decide⟩,17), (⟨10, by decide⟩,26), (⟨6, by decide⟩,10), (⟨12, by decide⟩,37), (⟨4, by decide⟩,5), (⟨15, by decide⟩,57), (⟨1, by decide⟩,1), (⟨21, by decide⟩,110), (⟨20, by decide⟩,100), (⟨14, by decide⟩,50), (⟨2, by decide⟩,2), (⟨17, by decide⟩,73), (⟨16, by decide⟩,65)]⟩,
  ⟨(14/3), [(⟨18, by decide⟩,81), (⟨9, by decide⟩,21), (⟨7, by decide⟩,13), (⟨11, by decide⟩,31), (⟨5, by decide⟩,7), (⟨13, by decide⟩,43), (⟨8, by decide⟩,17), (⟨10, by decide⟩,26), (⟨3, by decide⟩,3), (⟨21, by decide⟩,110), (⟨6, by decide⟩,10), (⟨15, by decide⟩,57), (⟨20, by decide⟩,100), (⟨12, by decide⟩,37), (⟨4, by decide⟩,5), (⟨14, by decide⟩,50), (⟨1, by decide⟩,1), (⟨17, by decide⟩,73), (⟨2, by decide⟩,2), (⟨16, by decide⟩,65), (⟨19, by decide⟩,91)]⟩,
  ⟨5, [(⟨7, by decide⟩,13), (⟨13, by decide⟩,43), (⟨21, by decide⟩,110), (⟨5, by decide⟩,7), (⟨20, by decide⟩,100), (⟨10, by decide⟩,26), (⟨15, by decide⟩,57), (⟨8, by decide⟩,17), (⟨12, by decide⟩,37), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨4, by decide⟩,5), (⟨16, by decide⟩,65), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨19, by decide⟩,91), (⟨18, by decide⟩,82), (⟨9, by decide⟩,22), (⟨11, by decide⟩,32)]⟩,
  ⟨(16/3), [(⟨15, by decide⟩,57), (⟨5, by decide⟩,7), (⟨10, by decide⟩,26), (⟨12, by decide⟩,37), (⟨8, by decide⟩,17), (⟨14, by decide⟩,50), (⟨6, by decide⟩,10), (⟨17, by decide⟩,73), (⟨3, by decide⟩,3), (⟨16, by decide⟩,65), (⟨4, by decide⟩,5), (⟨19, by decide⟩,91), (⟨1, by decide⟩,1), (⟨18, by decide⟩,82), (⟨2, by decide⟩,2), (⟨11, by decide⟩,32), (⟨9, by decide⟩,22), (⟨21, by decide⟩,111), (⟨13, by decide⟩,44), (⟨20, by decide⟩,101), (⟨7, by decide⟩,14)]⟩
]
private theorem ramsey22Paths5Part0_checked :
    ramseyCellCheck 29 7 6 (16/3) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Paths5Part0 = true := by decide +kernel

private def ramsey22Paths5Part1 : List (RamseyCell 22) := [
  ⟨(94/17), [(⟨10, by decide⟩,26), (⟨5, by decide⟩,7), (⟨12, by decide⟩,37), (⟨8, by decide⟩,17), (⟨14, by decide⟩,50), (⟨17, by decide⟩,73), (⟨6, by decide⟩,10), (⟨3, by decide⟩,3), (⟨16, by decide⟩,65), (⟨19, by decide⟩,91), (⟨4, by decide⟩,5), (⟨18, by decide⟩,82), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨21, by decide⟩,111), (⟨11, by decide⟩,32), (⟨9, by decide⟩,22), (⟨20, by decide⟩,101), (⟨13, by decide⟩,44), (⟨7, by decide⟩,14), (⟨15, by decide⟩,58)]⟩,
  ⟨(113/19), [(⟨16, by decide⟩,65), (⟨19, by decide⟩,91), (⟨6, by decide⟩,10), (⟨18, by decide⟩,82), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨21, by decide⟩,111), (⟨20, by decide⟩,101), (⟨1, by decide⟩,1), (⟨11, by decide⟩,32), (⟨13, by decide⟩,44), (⟨2, by decide⟩,2), (⟨9, by decide⟩,22), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨17, by decide⟩,74), (⟨10, by decide⟩,27), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8)]⟩,
  ⟨6, [(⟨6, by decide⟩,10), (⟨18, by decide⟩,82), (⟨3, by decide⟩,3), (⟨21, by decide⟩,111), (⟨4, by decide⟩,5), (⟨20, by decide⟩,101), (⟨11, by decide⟩,32), (⟨1, by decide⟩,1), (⟨13, by decide⟩,44), (⟨9, by decide⟩,22), (⟨2, by decide⟩,2), (⟨15, by decide⟩,58), (⟨7, by decide⟩,14), (⟨17, by decide⟩,74), (⟨12, by decide⟩,38), (⟨10, by decide⟩,27), (⟨14, by decide⟩,51), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨16, by decide⟩,66), (⟨19, by decide⟩,92)]⟩,
  ⟨(58/9), [(⟨6, by decide⟩,10), (⟨21, by decide⟩,111), (⟨20, by decide⟩,101), (⟨3, by decide⟩,3), (⟨4, by decide⟩,5), (⟨13, by decide⟩,44), (⟨11, by decide⟩,32), (⟨15, by decide⟩,58), (⟨9, by decide⟩,22), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨17, by decide⟩,74), (⟨7, by decide⟩,14), (⟨12, by decide⟩,38), (⟨14, by decide⟩,51), (⟨10, by decide⟩,27), (⟨16, by decide⟩,66), (⟨19, by decide⟩,92), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨18, by decide⟩,83)]⟩,
  ⟨(97/14), [(⟨3, by decide⟩,3), (⟨13, by decide⟩,44), (⟨4, by decide⟩,5), (⟨15, by decide⟩,58), (⟨11, by decide⟩,32), (⟨17, by decide⟩,74), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨12, by decide⟩,38), (⟨19, by decide⟩,92), (⟨16, by decide⟩,66), (⟨1, by decide⟩,1), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨2, by decide⟩,2), (⟨18, by decide⟩,83), (⟨21, by decide⟩,112), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨20, by decide⟩,102), (⟨6, by decide⟩,11)]⟩,
  ⟨(22/3), [(⟨15, by decide⟩,58), (⟨13, by decide⟩,44), (⟨3, by decide⟩,3), (⟨17, by decide⟩,74), (⟨11, by decide⟩,32), (⟨4, by decide⟩,5), (⟨19, by decide⟩,92), (⟨9, by decide⟩,22), (⟨14, by decide⟩,51), (⟨16, by decide⟩,66), (⟨12, by decide⟩,38), (⟨18, by decide⟩,83), (⟨10, by decide⟩,27), (⟨21, by decide⟩,112), (⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨20, by decide⟩,102), (⟨8, by decide⟩,18), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11)]⟩,
  ⟨(87/11), [(⟨3, by decide⟩,3), (⟨16, by decide⟩,66), (⟨14, by decide⟩,51), (⟨4, by decide⟩,5), (⟨21, by decide⟩,112), (⟨9, by decide⟩,22), (⟨18, by decide⟩,83), (⟨12, by decide⟩,38), (⟨20, by decide⟩,102), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨15, by decide⟩,59), (⟨17, by decide⟩,75), (⟨13, by decide⟩,45), (⟨19, by decide⟩,93), (⟨11, by decide⟩,33)]⟩,
  ⟨(25/3), [(⟨4, by decide⟩,5), (⟨10, by decide⟩,27), (⟨7, by decide⟩,14), (⟨8, by decide⟩,18), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨17, by decide⟩,75), (⟨15, by decide⟩,59), (⟨5, by decide⟩,8), (⟨19, by decide⟩,93), (⟨13, by decide⟩,45), (⟨6, by decide⟩,11), (⟨21, by decide⟩,113), (⟨11, by decide⟩,33), (⟨16, by decide⟩,67), (⟨18, by decide⟩,84), (⟨14, by decide⟩,52), (⟨20, by decide⟩,103), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨3, by decide⟩,4)]⟩,
  ⟨(37/4), [(⟨7, by decide⟩,14), (⟨17, by decide⟩,75), (⟨19, by decide⟩,93), (⟨8, by decide⟩,18), (⟨15, by decide⟩,59), (⟨21, by decide⟩,113), (⟨13, by decide⟩,45), (⟨18, by decide⟩,84), (⟨16, by decide⟩,67), (⟨20, by decide⟩,103), (⟨14, by decide⟩,52), (⟨2, by decide⟩,2), (⟨11, by decide⟩,33), (⟨5, by decide⟩,8), (⟨1, by decide⟩,1), (⟨6, by decide⟩,11), (⟨12, by decide⟩,39), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6)]⟩,
  ⟨(128/13), [(⟨16, by decide⟩,67), (⟨14, by decide⟩,52), (⟨11, by decide⟩,33), (⟨12, by decide⟩,39), (⟨5, by decide⟩,8), (⟨6, by decide⟩,11), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨9, by decide⟩,23), (⟨10, by decide⟩,28), (⟨19, by decide⟩,94), (⟨17, by decide⟩,76), (⟨21, by decide⟩,114), (⟨15, by decide⟩,60), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨7, by decide⟩,15), (⟨18, by decide⟩,85), (⟨20, by decide⟩,104), (⟨8, by decide⟩,19), (⟨13, by decide⟩,46)]⟩,
  ⟨(31/3), [(⟨12, by decide⟩,39), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨21, by decide⟩,114), (⟨19, by decide⟩,94), (⟨9, by decide⟩,23), (⟨2, by decide⟩,2), (⟨17, by decide⟩,76), (⟨10, by decide⟩,28), (⟨1, by decide⟩,1), (⟨15, by decide⟩,60), (⟨20, by decide⟩,104), (⟨18, by decide⟩,85), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨7, by decide⟩,15), (⟨4, by decide⟩,6), (⟨8, by decide⟩,19), (⟨3, by decide⟩,4), (⟨14, by decide⟩,53), (⟨11, by decide⟩,34)]⟩,
  ⟨(205/19), [(⟨17, by decide⟩,76), (⟨6, by decide⟩,11), (⟨5, by decide⟩,8), (⟨9, by decide⟩,23), (⟨20, by decide⟩,104), (⟨10, by decide⟩,28), (⟨15, by decide⟩,60), (⟨18, by decide⟩,85), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨14, by decide⟩,53), (⟨7, by decide⟩,15), (⟨8, by decide⟩,19), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨21, by decide⟩,115), (⟨19, by decide⟩,95)]⟩
]
private theorem ramsey22Paths5Part1_checked :
    ramseyCellCheck 29 7 6 (205/19) (⟨0, by decide⟩ : Fin 22) (16/3)
      ramsey22Paths5Part1 = true := by decide +kernel

private def ramsey22Paths5Part2 : List (RamseyCell 22) := [
  ⟨(149/13), [(⟨6, by decide⟩,11), (⟨10, by decide⟩,28), (⟨5, by decide⟩,8), (⟨16, by decide⟩,68), (⟨13, by decide⟩,46), (⟨2, by decide⟩,2), (⟨14, by decide⟩,53), (⟨1, by decide⟩,1), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨21, by decide⟩,115), (⟨11, by decide⟩,34), (⟨19, by decide⟩,95), (⟨4, by decide⟩,6), (⟨12, by decide⟩,40), (⟨3, by decide⟩,4), (⟨17, by decide⟩,77), (⟨20, by decide⟩,105), (⟨18, by decide⟩,86), (⟨15, by decide⟩,61), (⟨9, by decide⟩,24)]⟩,
  ⟨12, [(⟨14, by decide⟩,53), (⟨21, by decide⟩,115), (⟨19, by decide⟩,95), (⟨2, by decide⟩,2), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨11, by decide⟩,34), (⟨20, by decide⟩,105), (⟨1, by decide⟩,1), (⟨17, by decide⟩,77), (⟨12, by decide⟩,40), (⟨18, by decide⟩,86), (⟨4, by decide⟩,6), (⟨3, by decide⟩,4), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨9, by decide⟩,24), (⟨10, by decide⟩,29), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨13, by decide⟩,47)]⟩,
  ⟨(162/13), [(⟨20, by decide⟩,105), (⟨17, by decide⟩,77), (⟨11, by decide⟩,34), (⟨8, by decide⟩,19), (⟨12, by decide⟩,40), (⟨2, by decide⟩,2), (⟨18, by decide⟩,86), (⟨7, by decide⟩,15), (⟨1, by decide⟩,1), (⟨15, by decide⟩,61), (⟨4, by decide⟩,6), (⟨16, by decide⟩,69), (⟨3, by decide⟩,4), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨21, by decide⟩,116), (⟨13, by decide⟩,47), (⟨6, by decide⟩,12), (⟨14, by decide⟩,54), (⟨19, by decide⟩,96), (⟨5, by decide⟩,9)]⟩,
  ⟨(193/15), [(⟨11, by decide⟩,34), (⟨12, by decide⟩,40), (⟨8, by decide⟩,19), (⟨7, by decide⟩,15), (⟨2, by decide⟩,2), (⟨15, by decide⟩,61), (⟨16, by decide⟩,69), (⟨1, by decide⟩,1), (⟨4, by decide⟩,6), (⟨21, by decide⟩,116), (⟨10, by decide⟩,29), (⟨3, by decide⟩,4), (⟨9, by decide⟩,24), (⟨13, by decide⟩,47), (⟨19, by decide⟩,96), (⟨14, by decide⟩,54), (⟨6, by decide⟩,12), (⟨20, by decide⟩,106), (⟨5, by decide⟩,9), (⟨17, by decide⟩,78), (⟨18, by decide⟩,87)]⟩,
  ⟨(253/19), [(⟨16, by decide⟩,69), (⟨7, by decide⟩,15), (⟨21, by decide⟩,116), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨19, by decide⟩,96), (⟨4, by decide⟩,6), (⟨13, by decide⟩,47), (⟨10, by decide⟩,29), (⟨14, by decide⟩,54), (⟨9, by decide⟩,24), (⟨20, by decide⟩,106), (⟨3, by decide⟩,4), (⟨17, by decide⟩,78), (⟨6, by decide⟩,12), (⟨18, by decide⟩,87), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨8, by decide⟩,20)]⟩,
  ⟨(263/19), [(⟨2, by decide⟩,2), (⟨20, by decide⟩,106), (⟨13, by decide⟩,47), (⟨14, by decide⟩,54), (⟨10, by decide⟩,29), (⟨9, by decide⟩,24), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨17, by decide⟩,78), (⟨18, by decide⟩,87), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨5, by decide⟩,9), (⟨12, by decide⟩,41), (⟨11, by decide⟩,35), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨21, by decide⟩,117), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨19, by decide⟩,97)]⟩,
  ⟨(199/14), [(⟨2, by decide⟩,2), (⟨10, by decide⟩,29), (⟨17, by decide⟩,78), (⟨9, by decide⟩,24), (⟨18, by decide⟩,87), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨6, by decide⟩,12), (⟨12, by decide⟩,41), (⟨21, by decide⟩,117), (⟨15, by decide⟩,62), (⟨11, by decide⟩,35), (⟨16, by decide⟩,70), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨19, by decide⟩,97), (⟨7, by decide⟩,16), (⟨20, by decide⟩,107), (⟨13, by decide⟩,48), (⟨14, by decide⟩,55)]⟩,
  ⟨(250/17), [(⟨2, by decide⟩,2), (⟨21, by decide⟩,117), (⟨4, by decide⟩,6), (⟨1, by decide⟩,1), (⟨15, by decide⟩,62), (⟨16, by decide⟩,70), (⟨12, by decide⟩,41), (⟨6, by decide⟩,12), (⟨3, by decide⟩,4), (⟨11, by decide⟩,35), (⟨19, by decide⟩,97), (⟨5, by decide⟩,9), (⟨20, by decide⟩,107), (⟨8, by decide⟩,20), (⟨7, by decide⟩,16), (⟨14, by decide⟩,55), (⟨13, by decide⟩,48), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25)]⟩,
  ⟨(213/14), [(⟨2, by decide⟩,2), (⟨12, by decide⟩,41), (⟨4, by decide⟩,6), (⟨19, by decide⟩,97), (⟨11, by decide⟩,35), (⟨20, by decide⟩,107), (⟨6, by decide⟩,12), (⟨1, by decide⟩,1), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨8, by decide⟩,20), (⟨14, by decide⟩,55), (⟨17, by decide⟩,79), (⟨13, by decide⟩,48), (⟨18, by decide⟩,88), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨21, by decide⟩,118), (⟨9, by decide⟩,25), (⟨15, by decide⟩,63), (⟨16, by decide⟩,71)]⟩,
  ⟨(255/16), [(⟨6, by decide⟩,12), (⟨17, by decide⟩,79), (⟨18, by decide⟩,88), (⟨14, by decide⟩,55), (⟨3, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,48), (⟨8, by decide⟩,20), (⟨21, by decide⟩,118), (⟨5, by decide⟩,9), (⟨7, by decide⟩,16), (⟨10, by decide⟩,30), (⟨9, by decide⟩,25), (⟨16, by decide⟩,71), (⟨15, by decide⟩,63), (⟨19, by decide⟩,98), (⟨20, by decide⟩,108), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7)]⟩,
  ⟨(50/3), [(⟨8, by decide⟩,20), (⟨3, by decide⟩,4), (⟨5, by decide⟩,9), (⟨1, by decide⟩,1), (⟨7, by decide⟩,16), (⟨19, by decide⟩,98), (⟨10, by decide⟩,30), (⟨16, by decide⟩,71), (⟨20, by decide⟩,108), (⟨15, by decide⟩,63), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨11, by decide⟩,36), (⟨18, by decide⟩,89), (⟨17, by decide⟩,80), (⟨21, by decide⟩,119), (⟨14, by decide⟩,56), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨13, by decide⟩,49), (⟨6, by decide⟩,13)]⟩,
  ⟨(86/5), [(⟨10, by decide⟩,30), (⟨5, by decide⟩,9), (⟨3, by decide⟩,4), (⟨7, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,25), (⟨12, by decide⟩,42), (⟨18, by decide⟩,89), (⟨21, by decide⟩,119), (⟨17, by decide⟩,80), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨19, by decide⟩,99), (⟨4, by decide⟩,7), (⟨20, by decide⟩,109), (⟨6, by decide⟩,13), (⟨2, by decide⟩,3), (⟨8, by decide⟩,21), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64)]⟩
]
private theorem ramsey22Paths5Part2_checked :
    ramseyCellCheck 29 7 6 (86/5) (⟨0, by decide⟩ : Fin 22) (205/19)
      ramsey22Paths5Part2 = true := by decide +kernel

private def ramsey22Paths5Part3 : List (RamseyCell 22) := [
  ⟨(71/4), [(⟨12, by decide⟩,42), (⟨3, by decide⟩,4), (⟨9, by decide⟩,25), (⟨1, by decide⟩,1), (⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨13, by decide⟩,49), (⟨20, by decide⟩,109), (⟨19, by decide⟩,99), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨6, by decide⟩,13), (⟨4, by decide⟩,7), (⟨8, by decide⟩,21), (⟨2, by decide⟩,3), (⟨10, by decide⟩,31), (⟨21, by decide⟩,120), (⟨18, by decide⟩,90), (⟨5, by decide⟩,10), (⟨7, by decide⟩,17), (⟨17, by decide⟩,81)]⟩,
  ⟨(91/5), [(⟨11, by decide⟩,36), (⟨14, by decide⟩,56), (⟨20, by decide⟩,109), (⟨19, by decide⟩,99), (⟨1, by decide⟩,1), (⟨13, by decide⟩,49), (⟨16, by decide⟩,72), (⟨15, by decide⟩,64), (⟨21, by decide⟩,120), (⟨6, by decide⟩,13), (⟨8, by decide⟩,21), (⟨4, by decide⟩,7), (⟨18, by decide⟩,90), (⟨10, by decide⟩,31), (⟨17, by decide⟩,81), (⟨2, by decide⟩,3), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨5, by decide⟩,10), (⟨9, by decide⟩,26), (⟨3, by decide⟩,5)]⟩,
  ⟨(56/3), [(⟨16, by decide⟩,72), (⟨1, by decide⟩,1), (⟨15, by decide⟩,64), (⟨21, by decide⟩,120), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨6, by decide⟩,13), (⟨10, by decide⟩,31), (⟨4, by decide⟩,7), (⟨12, by decide⟩,43), (⟨7, by decide⟩,17), (⟨9, by decide⟩,26), (⟨2, by decide⟩,3), (⟨20, by decide⟩,110), (⟨5, by decide⟩,10), (⟨14, by decide⟩,57), (⟨19, by decide⟩,100), (⟨11, by decide⟩,37), (⟨3, by decide⟩,5), (⟨13, by decide⟩,50)]⟩,
  ⟨19, [(⟨1, by decide⟩,1), (⟨18, by decide⟩,90), (⟨17, by decide⟩,81), (⟨8, by decide⟩,21), (⟨10, by decide⟩,31), (⟨6, by decide⟩,13), (⟨12, by decide⟩,43), (⟨20, by decide⟩,110), (⟨4, by decide⟩,7), (⟨19, by decide⟩,100), (⟨9, by decide⟩,26), (⟨14, by decide⟩,57), (⟨7, by decide⟩,17), (⟨11, by decide⟩,37), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨3, by decide⟩,5), (⟨21, by decide⟩,121), (⟨15, by decide⟩,65)]⟩,
  ⟨(58/3), [(⟨17, by decide⟩,81), (⟨1, by decide⟩,1), (⟨10, by decide⟩,31), (⟨8, by decide⟩,21), (⟨20, by decide⟩,110), (⟨12, by decide⟩,43), (⟨6, by decide⟩,13), (⟨19, by decide⟩,100), (⟨14, by decide⟩,57), (⟨4, by decide⟩,7), (⟨9, by decide⟩,26), (⟨11, by decide⟩,37), (⟨7, by decide⟩,17), (⟨13, by decide⟩,50), (⟨5, by decide⟩,10), (⟨16, by decide⟩,73), (⟨2, by decide⟩,3), (⟨21, by decide⟩,121), (⟨15, by decide⟩,65), (⟨3, by decide⟩,5), (⟨18, by decide⟩,91)]⟩,
  ⟨(332/17), [(⟨1, by decide⟩,1), (⟨20, by decide⟩,110), (⟨10, by decide⟩,31), (⟨8, by decide⟩,21), (⟨19, by decide⟩,100), (⟨12, by decide⟩,43), (⟨6, by decide⟩,13), (⟨14, by decide⟩,57), (⟨9, by decide⟩,26), (⟨4, by decide⟩,7), (⟨11, by decide⟩,37), (⟨7, by decide⟩,17), (⟨13, by decide⟩,50), (⟨16, by decide⟩,73), (⟨21, by decide⟩,121), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨3, by decide⟩,5), (⟨17, by decide⟩,82)]⟩,
  ⟨(379/19), [(⟨10, by decide⟩,31), (⟨12, by decide⟩,43), (⟨1, by decide⟩,1), (⟨8, by decide⟩,21), (⟨14, by decide⟩,57), (⟨6, by decide⟩,13), (⟨21, by decide⟩,121), (⟨11, by decide⟩,37), (⟨16, by decide⟩,73), (⟨9, by decide⟩,26), (⟨13, by decide⟩,50), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨5, by decide⟩,10), (⟨17, by decide⟩,82), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨20, by decide⟩,111), (⟨19, by decide⟩,101)]⟩,
  ⟨20, [(⟨8, by decide⟩,21), (⟨1, by decide⟩,1), (⟨14, by decide⟩,57), (⟨21, by decide⟩,121), (⟨6, by decide⟩,13), (⟨16, by decide⟩,73), (⟨11, by decide⟩,37), (⟨9, by decide⟩,26), (⟨13, by decide⟩,50), (⟨7, by decide⟩,17), (⟨15, by decide⟩,65), (⟨4, by decide⟩,7), (⟨18, by decide⟩,91), (⟨5, by decide⟩,10), (⟨17, by decide⟩,82), (⟨2, by decide⟩,3), (⟨20, by decide⟩,111), (⟨3, by decide⟩,5), (⟨19, by decide⟩,101), (⟨10, by decide⟩,32), (⟨12, by decide⟩,44)]⟩,
  ⟨(41/2), [(⟨1, by decide⟩,1), (⟨16, by decide⟩,73), (⟨6, by decide⟩,13), (⟨11, by decide⟩,37), (⟨13, by decide⟩,50), (⟨9, by decide⟩,26), (⟨15, by decide⟩,65), (⟨18, by decide⟩,91), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨17, by decide⟩,82), (⟨5, by decide⟩,10), (⟨20, by decide⟩,111), (⟨19, by decide⟩,101), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨10, by decide⟩,32), (⟨21, by decide⟩,122), (⟨14, by decide⟩,58), (⟨8, by decide⟩,22)]⟩,
  ⟨(62/3), [(⟨11, by decide⟩,37), (⟨18, by decide⟩,91), (⟨1, by decide⟩,1), (⟨6, by decide⟩,13), (⟨15, by decide⟩,65), (⟨9, by decide⟩,26), (⟨17, by decide⟩,82), (⟨7, by decide⟩,17), (⟨20, by decide⟩,111), (⟨4, by decide⟩,7), (⟨19, by decide⟩,101), (⟨5, by decide⟩,10), (⟨2, by decide⟩,3), (⟨21, by decide⟩,122), (⟨3, by decide⟩,5), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51)]⟩,
  ⟨21, [(⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨19, by decide⟩,101), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨21, by decide⟩,122), (⟨12, by decide⟩,44), (⟨14, by decide⟩,58), (⟨2, by decide⟩,3), (⟨10, by decide⟩,32), (⟨16, by decide⟩,74), (⟨3, by decide⟩,5), (⟨8, by decide⟩,22), (⟨18, by decide⟩,92), (⟨13, by decide⟩,51), (⟨11, by decide⟩,38), (⟨15, by decide⟩,66), (⟨9, by decide⟩,27), (⟨17, by decide⟩,83), (⟨6, by decide⟩,14), (⟨20, by decide⟩,112)]⟩,
  ⟨(171/8), [(⟨1, by decide⟩,1), (⟨7, by decide⟩,17), (⟨4, by decide⟩,7), (⟨21, by decide⟩,122), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨12, by decide⟩,44), (⟨16, by decide⟩,74), (⟨10, by decide⟩,32), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨18, by decide⟩,92), (⟨8, by decide⟩,22), (⟨13, by decide⟩,51), (⟨15, by decide⟩,66), (⟨11, by decide⟩,38), (⟨17, by decide⟩,83), (⟨20, by decide⟩,112), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨19, by decide⟩,102)]⟩
]
private theorem ramsey22Paths5Part3_checked :
    ramseyCellCheck 29 7 6 (171/8) (⟨0, by decide⟩ : Fin 22) (86/5)
      ramsey22Paths5Part3 = true := by decide +kernel

private def ramsey22Paths5Part4 : List (RamseyCell 22) := [
  ⟨(307/14), [(⟨1, by decide⟩,1), (⟨4, by decide⟩,7), (⟨5, by decide⟩,10), (⟨14, by decide⟩,58), (⟨16, by decide⟩,74), (⟨12, by decide⟩,44), (⟨18, by decide⟩,92), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨13, by decide⟩,51), (⟨2, by decide⟩,3), (⟨20, by decide⟩,112), (⟨17, by decide⟩,83), (⟨3, by decide⟩,5), (⟨8, by decide⟩,22), (⟨11, by decide⟩,38), (⟨19, by decide⟩,102), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨21, by decide⟩,123), (⟨7, by decide⟩,18)]⟩,
  ⟨(67/3), [(⟨16, by decide⟩,74), (⟨14, by decide⟩,58), (⟨4, by decide⟩,7), (⟨18, by decide⟩,92), (⟨12, by decide⟩,44), (⟨5, by decide⟩,10), (⟨20, by decide⟩,112), (⟨10, by decide⟩,32), (⟨15, by decide⟩,66), (⟨17, by decide⟩,83), (⟨13, by decide⟩,51), (⟨19, by decide⟩,102), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨21, by decide⟩,123), (⟨9, by decide⟩,27), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨1, by decide⟩,2)]⟩,
  ⟨(252/11), [(⟨4, by decide⟩,7), (⟨17, by decide⟩,83), (⟨15, by decide⟩,66), (⟨5, by decide⟩,10), (⟨10, by decide⟩,32), (⟨19, by decide⟩,102), (⟨13, by decide⟩,51), (⟨21, by decide⟩,123), (⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨16, by decide⟩,75), (⟨18, by decide⟩,93), (⟨14, by decide⟩,59), (⟨20, by decide⟩,113), (⟨12, by decide⟩,45), (⟨1, by decide⟩,2)]⟩,
  ⟨(70/3), [(⟨11, by decide⟩,38), (⟨8, by decide⟩,22), (⟨9, by decide⟩,27), (⟨3, by decide⟩,5), (⟨18, by decide⟩,93), (⟨2, by decide⟩,3), (⟨16, by decide⟩,75), (⟨20, by decide⟩,113), (⟨14, by decide⟩,59), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨12, by decide⟩,45), (⟨17, by decide⟩,84), (⟨19, by decide⟩,103), (⟨15, by decide⟩,67), (⟨21, by decide⟩,124), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨4, by decide⟩,8), (⟨1, by decide⟩,2), (⟨5, by decide⟩,11)]⟩,
  ⟨(483/20), [(⟨9, by decide⟩,27), (⟨16, by decide⟩,75), (⟨14, by decide⟩,59), (⟨19, by decide⟩,103), (⟨17, by decide⟩,84), (⟨21, by decide⟩,124), (⟨15, by decide⟩,67), (⟨3, by decide⟩,5), (⟨12, by decide⟩,45), (⟨6, by decide⟩,14), (⟨2, by decide⟩,3), (⟨7, by decide⟩,18), (⟨13, by decide⟩,52), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨4, by decide⟩,8), (⟨5, by decide⟩,11), (⟨1, by decide⟩,2), (⟨8, by decide⟩,23), (⟨18, by decide⟩,94), (⟨20, by decide⟩,114)]⟩,
  ⟨(397/16), [(⟨15, by decide⟩,67), (⟨12, by decide⟩,45), (⟨13, by decide⟩,52), (⟨6, by decide⟩,14), (⟨7, by decide⟩,18), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨10, by decide⟩,33), (⟨11, by decide⟩,39), (⟨20, by decide⟩,114), (⟨18, by decide⟩,94), (⟨16, by decide⟩,76), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨8, by decide⟩,23), (⟨19, by decide⟩,104), (⟨21, by decide⟩,125), (⟨9, by decide⟩,28), (⟨14, by decide⟩,60), (⟨17, by decide⟩,85), (⟨1, by decide⟩,2)]⟩,
  ⟨(331/13), [(⟨7, by decide⟩,18), (⟨6, by decide⟩,14), (⟨20, by decide⟩,114), (⟨10, by decide⟩,33), (⟨3, by decide⟩,5), (⟨18, by decide⟩,94), (⟨11, by decide⟩,39), (⟨2, by decide⟩,3), (⟨16, by decide⟩,76), (⟨21, by decide⟩,125), (⟨19, by decide⟩,104), (⟨17, by decide⟩,85), (⟨14, by decide⟩,60), (⟨8, by decide⟩,23), (⟨5, by decide⟩,11), (⟨9, by decide⟩,28), (⟨4, by decide⟩,8), (⟨15, by decide⟩,68), (⟨12, by decide⟩,46), (⟨1, by decide⟩,2), (⟨13, by decide⟩,53)]⟩,
  ⟨(490/19), [(⟨6, by decide⟩,14), (⟨10, by decide⟩,33), (⟨16, by decide⟩,76), (⟨11, by decide⟩,39), (⟨19, by decide⟩,104), (⟨3, by decide⟩,5), (⟨17, by decide⟩,85), (⟨2, by decide⟩,3), (⟨14, by decide⟩,60), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨4, by decide⟩,8), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨20, by decide⟩,115), (⟨1, by decide⟩,2), (⟨18, by decide⟩,95), (⟨7, by decide⟩,19), (⟨21, by decide⟩,126)]⟩,
  ⟨(183/7), [(⟨17, by decide⟩,85), (⟨3, by decide⟩,5), (⟨14, by decide⟩,60), (⟨2, by decide⟩,3), (⟨15, by decide⟩,68), (⟨8, by decide⟩,23), (⟨9, by decide⟩,28), (⟨5, by decide⟩,11), (⟨12, by decide⟩,46), (⟨20, by decide⟩,115), (⟨4, by decide⟩,8), (⟨13, by decide⟩,53), (⟨18, by decide⟩,95), (⟨21, by decide⟩,126), (⟨19, by decide⟩,105), (⟨1, by decide⟩,2), (⟨16, by decide⟩,77), (⟨7, by decide⟩,19), (⟨10, by decide⟩,34), (⟨6, by decide⟩,15), (⟨11, by decide⟩,40)]⟩,
  ⟨(453/17), [(⟨15, by decide⟩,68), (⟨3, by decide⟩,5), (⟨2, by decide⟩,3), (⟨9, by decide⟩,28), (⟨8, by decide⟩,23), (⟨20, by decide⟩,115), (⟨12, by decide⟩,46), (⟨13, by decide⟩,53), (⟨5, by decide⟩,11), (⟨18, by decide⟩,95), (⟨21, by decide⟩,126), (⟨4, by decide⟩,8), (⟨19, by decide⟩,105), (⟨16, by decide⟩,77), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨17, by decide⟩,86), (⟨7, by decide⟩,19), (⟨1, by decide⟩,2), (⟨6, by decide⟩,15), (⟨14, by decide⟩,61)]⟩,
  ⟨(541/20), [(⟨3, by decide⟩,5), (⟨9, by decide⟩,28), (⟨12, by decide⟩,46), (⟨8, by decide⟩,23), (⟨21, by decide⟩,126), (⟨18, by decide⟩,95), (⟨2, by decide⟩,3), (⟨13, by decide⟩,53), (⟨19, by decide⟩,105), (⟨5, by decide⟩,11), (⟨16, by decide⟩,77), (⟨4, by decide⟩,8), (⟨17, by decide⟩,86), (⟨10, by decide⟩,34), (⟨11, by decide⟩,40), (⟨7, by decide⟩,19), (⟨14, by decide⟩,61), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨15, by decide⟩,69), (⟨20, by decide⟩,116)]⟩,
  ⟨(357/13), [(⟨3, by decide⟩,5), (⟨19, by decide⟩,105), (⟨8, by decide⟩,23), (⟨2, by decide⟩,3), (⟨16, by decide⟩,77), (⟨5, by decide⟩,11), (⟨17, by decide⟩,86), (⟨4, by decide⟩,8), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨7, by decide⟩,19), (⟨15, by decide⟩,69), (⟨20, by decide⟩,116), (⟨6, by decide⟩,15), (⟨1, by decide⟩,2), (⟨21, by decide⟩,127), (⟨18, by decide⟩,96), (⟨12, by decide⟩,47), (⟨9, by decide⟩,29), (⟨13, by decide⟩,54)]⟩
]
private theorem ramsey22Paths5Part4_checked :
    ramseyCellCheck 29 7 6 (357/13) (⟨0, by decide⟩ : Fin 22) (171/8)
      ramsey22Paths5Part4 = true := by decide +kernel

private def ramsey22Paths5Part5 : List (RamseyCell 22) := [
  ⟨(477/17), [(⟨2, by decide⟩,3), (⟨5, by decide⟩,11), (⟨11, by decide⟩,40), (⟨10, by decide⟩,34), (⟨14, by decide⟩,61), (⟨4, by decide⟩,8), (⟨20, by decide⟩,116), (⟨15, by decide⟩,69), (⟨21, by decide⟩,127), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨18, by decide⟩,96), (⟨19, by decide⟩,106), (⟨12, by decide⟩,47), (⟨13, by decide⟩,54), (⟨1, by decide⟩,2), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨16, by decide⟩,78), (⟨3, by decide⟩,6), (⟨17, by decide⟩,87)]⟩,
  ⟨(57/2), [(⟨14, by decide⟩,61), (⟨15, by decide⟩,69), (⟨11, by decide⟩,40), (⟨2, by decide⟩,3), (⟨21, by decide⟩,127), (⟨5, by decide⟩,11), (⟨10, by decide⟩,34), (⟨4, by decide⟩,8), (⟨18, by decide⟩,96), (⟨19, by decide⟩,106), (⟨7, by decide⟩,19), (⟨6, by decide⟩,15), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨1, by decide⟩,2), (⟨3, by decide⟩,6), (⟨20, by decide⟩,117)]⟩,
  ⟨29, [(⟨5, by decide⟩,11), (⟨19, by decide⟩,106), (⟨2, by decide⟩,3), (⟨4, by decide⟩,8), (⟨7, by decide⟩,19), (⟨13, by decide⟩,54), (⟨12, by decide⟩,47), (⟨16, by decide⟩,78), (⟨6, by decide⟩,15), (⟨17, by decide⟩,87), (⟨9, by decide⟩,29), (⟨8, by decide⟩,24), (⟨20, by decide⟩,117), (⟨21, by decide⟩,128), (⟨1, by decide⟩,2), (⟨14, by decide⟩,62), (⟨15, by decide⟩,70), (⟨3, by decide⟩,6), (⟨11, by decide⟩,41), (⟨10, by decide⟩,35), (⟨18, by decide⟩,97)]⟩
]
private theorem ramsey22Paths5Part5_checked :
    ramseyCellCheck 29 7 6 29 (⟨0, by decide⟩ : Fin 22) (357/13)
      ramsey22Paths5Part5 = true := by decide +kernel

private def ramsey22Join5Part0 := ramsey22Paths5Part0 ++ ramsey22Paths5Part1
private theorem ramsey22Join5Part0_checked :
    ramseyCellCheck 29 7 6 (205/19) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join5Part0 = true := ramseyCellCheck_append ramsey22Paths5Part0_checked ramsey22Paths5Part1_checked

private def ramsey22Join5Part1 := ramsey22Paths5Part2 ++ ramsey22Paths5Part3
private theorem ramsey22Join5Part1_checked :
    ramseyCellCheck 29 7 6 (171/8) (⟨0, by decide⟩ : Fin 22) (205/19)
      ramsey22Join5Part1 = true := ramseyCellCheck_append ramsey22Paths5Part2_checked ramsey22Paths5Part3_checked

private def ramsey22Join5Part2 := ramsey22Paths5Part4 ++ ramsey22Paths5Part5
private theorem ramsey22Join5Part2_checked :
    ramseyCellCheck 29 7 6 29 (⟨0, by decide⟩ : Fin 22) (171/8)
      ramsey22Join5Part2 = true := ramseyCellCheck_append ramsey22Paths5Part4_checked ramsey22Paths5Part5_checked

private def ramsey22Join5Part3 := ramsey22Join5Part0 ++ ramsey22Join5Part1
private theorem ramsey22Join5Part3_checked :
    ramseyCellCheck 29 7 6 (171/8) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join5Part3 = true := ramseyCellCheck_append ramsey22Join5Part0_checked ramsey22Join5Part1_checked

private def ramsey22Join5Part4 := ramsey22Join5Part3 ++ ramsey22Join5Part2
private theorem ramsey22Join5Part4_checked :
    ramseyCellCheck 29 7 6 29 (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join5Part4 = true := ramseyCellCheck_append ramsey22Join5Part3_checked ramsey22Join5Part2_checked

private theorem ramsey22Row5 : ramseyMaxGap 29 22 7 = 6 := by
  apply le_antisymm
  · have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramsey22Join5Part4_checked
    have h := ramseyBound_of_numericCover 29 7 6 22 (by norm_num)
      (by decide) (by norm_num) hcover
    norm_num at h
    exact h
  · apply ramsey22Witness (p := 29) (q := 7) (beta := 21)
      (left := 10) (right := 16) <;> try norm_num
    intro k
    fin_cases k
    · exact ⟨0, by norm_num [ramseyLiftValue]⟩
    · exact ⟨1, by norm_num [ramseyLiftValue]⟩
    · exact ⟨3, by norm_num [ramseyLiftValue]⟩
    · exact ⟨5, by norm_num [ramseyLiftValue]⟩
    · exact ⟨7, by norm_num [ramseyLiftValue]⟩
    · exact ⟨10, by norm_num [ramseyLiftValue]⟩
    · exact ⟨14, by norm_num [ramseyLiftValue]⟩
    · exact ⟨17, by norm_num [ramseyLiftValue]⟩
    · exact ⟨22, by norm_num [ramseyLiftValue]⟩
    · exact ⟨27, by norm_num [ramseyLiftValue]⟩
    · exact ⟨32, by norm_num [ramseyLiftValue]⟩
    · exact ⟨38, by norm_num [ramseyLiftValue]⟩
    · exact ⟨44, by norm_num [ramseyLiftValue]⟩
    · exact ⟨51, by norm_num [ramseyLiftValue]⟩
    · exact ⟨58, by norm_num [ramseyLiftValue]⟩
    · exact ⟨66, by norm_num [ramseyLiftValue]⟩
    · exact ⟨74, by norm_num [ramseyLiftValue]⟩
    · exact ⟨83, by norm_num [ramseyLiftValue]⟩
    · exact ⟨92, by norm_num [ramseyLiftValue]⟩
    · exact ⟨101, by norm_num [ramseyLiftValue]⟩
    · exact ⟨112, by norm_num [ramseyLiftValue]⟩
    · exact ⟨122, by norm_num [ramseyLiftValue]⟩

private def ramsey22Paths6Part0 : List (RamseyCell 22) := [
  ⟨(1/6), [(⟨2, by decide⟩,2), (⟨8, by decide⟩,31), (⟨4, by decide⟩,8), (⟨15, by decide⟩,109), (⟨14, by decide⟩,95), (⟨7, by decide⟩,24), (⟨16, by decide⟩,124), (⟨13, by decide⟩,82), (⟨17, by decide⟩,140), (⟨12, by decide⟩,70), (⟨18, by decide⟩,157), (⟨1, by decide⟩,1), (⟨11, by decide⟩,59), (⟨6, by decide⟩,18), (⟨19, by decide⟩,175), (⟨3, by decide⟩,5), (⟨10, by decide⟩,49), (⟨20, by decide⟩,194), (⟨9, by decide⟩,40), (⟨5, by decide⟩,13), (⟨21, by decide⟩,214)]⟩,
  ⟨(26/63), [(⟨8, by decide⟩,31), (⟨2, by decide⟩,2), (⟨4, by decide⟩,8), (⟨15, by decide⟩,109), (⟨14, by decide⟩,95), (⟨7, by decide⟩,24), (⟨16, by decide⟩,124), (⟨13, by decide⟩,82), (⟨17, by decide⟩,140), (⟨12, by decide⟩,70), (⟨18, by decide⟩,157), (⟨1, by decide⟩,1), (⟨11, by decide⟩,59), (⟨6, by decide⟩,18), (⟨19, by decide⟩,175), (⟨3, by decide⟩,5), (⟨10, by decide⟩,49), (⟨20, by decide⟩,194), (⟨9, by decide⟩,40), (⟨5, by decide⟩,13), (⟨21, by decide⟩,214)]⟩,
  ⟨(35/36), [(⟨2, by decide⟩,2), (⟨15, by decide⟩,109), (⟨16, by decide⟩,124), (⟨14, by decide⟩,95), (⟨17, by decide⟩,140), (⟨13, by decide⟩,82), (⟨4, by decide⟩,8), (⟨7, by decide⟩,24), (⟨18, by decide⟩,157), (⟨12, by decide⟩,70), (⟨19, by decide⟩,175), (⟨11, by decide⟩,59), (⟨20, by decide⟩,194), (⟨6, by decide⟩,18), (⟨1, by decide⟩,1), (⟨10, by decide⟩,49), (⟨3, by decide⟩,5), (⟨21, by decide⟩,214), (⟨9, by decide⟩,40), (⟨5, by decide⟩,13), (⟨8, by decide⟩,32)]⟩,
  ⟨(7/6), [(⟨12, by decide⟩,70), (⟨7, by decide⟩,24), (⟨4, by decide⟩,8), (⟨20, by decide⟩,194), (⟨11, by decide⟩,59), (⟨21, by decide⟩,214), (⟨10, by decide⟩,49), (⟨6, by decide⟩,18), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨9, by decide⟩,40), (⟨5, by decide⟩,13), (⟨8, by decide⟩,32), (⟨16, by decide⟩,125), (⟨15, by decide⟩,110), (⟨17, by decide⟩,141), (⟨14, by decide⟩,96), (⟨18, by decide⟩,158), (⟨13, by decide⟩,83), (⟨2, by decide⟩,3), (⟨19, by decide⟩,176)]⟩,
  ⟨(50/33), [(⟨20, by decide⟩,194), (⟨7, by decide⟩,24), (⟨4, by decide⟩,8), (⟨11, by decide⟩,59), (⟨21, by decide⟩,214), (⟨10, by decide⟩,49), (⟨6, by decide⟩,18), (⟨1, by decide⟩,1), (⟨9, by decide⟩,40), (⟨3, by decide⟩,5), (⟨5, by decide⟩,13), (⟨16, by decide⟩,125), (⟨15, by decide⟩,110), (⟨17, by decide⟩,141), (⟨8, by decide⟩,32), (⟨14, by decide⟩,96), (⟨18, by decide⟩,158), (⟨13, by decide⟩,83), (⟨19, by decide⟩,176), (⟨12, by decide⟩,71), (⟨2, by decide⟩,3)]⟩,
  ⟨(31/15), [(⟨4, by decide⟩,8), (⟨10, by decide⟩,49), (⟨6, by decide⟩,18), (⟨9, by decide⟩,40), (⟨16, by decide⟩,125), (⟨17, by decide⟩,141), (⟨15, by decide⟩,110), (⟨18, by decide⟩,158), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨14, by decide⟩,96), (⟨19, by decide⟩,176), (⟨13, by decide⟩,83), (⟨8, by decide⟩,32), (⟨20, by decide⟩,195), (⟨5, by decide⟩,13), (⟨12, by decide⟩,71), (⟨21, by decide⟩,215), (⟨11, by decide⟩,60), (⟨7, by decide⟩,25), (⟨2, by decide⟩,3)]⟩,
  ⟨(8/3), [(⟨6, by decide⟩,18), (⟨17, by decide⟩,141), (⟨16, by decide⟩,125), (⟨18, by decide⟩,158), (⟨9, by decide⟩,40), (⟨15, by decide⟩,110), (⟨19, by decide⟩,176), (⟨14, by decide⟩,96), (⟨20, by decide⟩,195), (⟨13, by decide⟩,83), (⟨3, by decide⟩,5), (⟨1, by decide⟩,1), (⟨21, by decide⟩,215), (⟨8, by decide⟩,32), (⟨5, by decide⟩,13), (⟨12, by decide⟩,71), (⟨11, by decide⟩,60), (⟨7, by decide⟩,25), (⟨2, by decide⟩,3), (⟨10, by decide⟩,50), (⟨4, by decide⟩,9)]⟩,
  ⟨(19/6), [(⟨6, by decide⟩,18), (⟨13, by decide⟩,83), (⟨12, by decide⟩,71), (⟨8, by decide⟩,32), (⟨3, by decide⟩,5), (⟨1, by decide⟩,1), (⟨5, by decide⟩,13), (⟨11, by decide⟩,60), (⟨7, by decide⟩,25), (⟨10, by decide⟩,50), (⟨17, by decide⟩,142), (⟨18, by decide⟩,159), (⟨16, by decide⟩,126), (⟨19, by decide⟩,177), (⟨15, by decide⟩,111), (⟨2, by decide⟩,3), (⟨4, by decide⟩,9), (⟨20, by decide⟩,196), (⟨14, by decide⟩,97), (⟨21, by decide⟩,216), (⟨9, by decide⟩,41)]⟩,
  ⟨(140/39), [(⟨12, by decide⟩,71), (⟨8, by decide⟩,32), (⟨3, by decide⟩,5), (⟨11, by decide⟩,60), (⟨5, by decide⟩,13), (⟨1, by decide⟩,1), (⟨7, by decide⟩,25), (⟨18, by decide⟩,159), (⟨17, by decide⟩,142), (⟨10, by decide⟩,50), (⟨19, by decide⟩,177), (⟨16, by decide⟩,126), (⟨20, by decide⟩,196), (⟨15, by decide⟩,111), (⟨21, by decide⟩,216), (⟨14, by decide⟩,97), (⟨4, by decide⟩,9), (⟨2, by decide⟩,3), (⟨9, by decide⟩,41), (⟨6, by decide⟩,19), (⟨13, by decide⟩,84)]⟩,
  ⟨(73/18), [(⟨8, by decide⟩,32), (⟨11, by decide⟩,60), (⟨18, by decide⟩,159), (⟨19, by decide⟩,177), (⟨17, by decide⟩,142), (⟨20, by decide⟩,196), (⟨3, by decide⟩,5), (⟨5, by decide⟩,13), (⟨16, by decide⟩,126), (⟨21, by decide⟩,216), (⟨15, by decide⟩,111), (⟨1, by decide⟩,1), (⟨10, by decide⟩,50), (⟨7, by decide⟩,25), (⟨14, by decide⟩,97), (⟨13, by decide⟩,84), (⟨9, by decide⟩,41), (⟨4, by decide⟩,9), (⟨2, by decide⟩,3), (⟨6, by decide⟩,19), (⟨12, by decide⟩,72)]⟩,
  ⟨(146/33), [(⟨11, by decide⟩,60), (⟨19, by decide⟩,177), (⟨18, by decide⟩,159), (⟨20, by decide⟩,196), (⟨17, by decide⟩,142), (⟨21, by decide⟩,216), (⟨16, by decide⟩,126), (⟨5, by decide⟩,13), (⟨3, by decide⟩,5), (⟨15, by decide⟩,111), (⟨10, by decide⟩,50), (⟨7, by decide⟩,25), (⟨1, by decide⟩,1), (⟨14, by decide⟩,97), (⟨13, by decide⟩,84), (⟨9, by decide⟩,41), (⟨4, by decide⟩,9), (⟨6, by decide⟩,19), (⟨12, by decide⟩,72), (⟨2, by decide⟩,3), (⟨8, by decide⟩,33)]⟩,
  ⟨(227/48), [(⟨15, by decide⟩,111), (⟨5, by decide⟩,13), (⟨3, by decide⟩,5), (⟨10, by decide⟩,50), (⟨14, by decide⟩,97), (⟨7, by decide⟩,25), (⟨1, by decide⟩,1), (⟨13, by decide⟩,84), (⟨9, by decide⟩,41), (⟨12, by decide⟩,72), (⟨4, by decide⟩,9), (⟨6, by decide⟩,19), (⟨2, by decide⟩,3), (⟨19, by decide⟩,178), (⟨18, by decide⟩,160), (⟨20, by decide⟩,197), (⟨8, by decide⟩,33), (⟨17, by decide⟩,143), (⟨11, by decide⟩,61), (⟨21, by decide⟩,217), (⟨16, by decide⟩,127)]⟩
]
private theorem ramsey22Paths6Part0_checked :
    ramseyCellCheck 29 14 (17/3) (227/48) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Paths6Part0 = true := by decide +kernel

private def ramsey22Paths6Part1 : List (RamseyCell 22) := [
  ⟨(31/6), [(⟨5, by decide⟩,13), (⟨7, by decide⟩,25), (⟨3, by decide⟩,5), (⟨13, by decide⟩,84), (⟨9, by decide⟩,41), (⟨1, by decide⟩,1), (⟨12, by decide⟩,72), (⟨20, by decide⟩,197), (⟨19, by decide⟩,178), (⟨21, by decide⟩,217), (⟨18, by decide⟩,160), (⟨17, by decide⟩,143), (⟨6, by decide⟩,19), (⟨4, by decide⟩,9), (⟨16, by decide⟩,127), (⟨11, by decide⟩,61), (⟨8, by decide⟩,33), (⟨2, by decide⟩,3), (⟨15, by decide⟩,112), (⟨14, by decide⟩,98), (⟨10, by decide⟩,51)]⟩,
  ⟨(167/30), [(⟨5, by decide⟩,13), (⟨13, by decide⟩,84), (⟨7, by decide⟩,25), (⟨3, by decide⟩,5), (⟨9, by decide⟩,41), (⟨20, by decide⟩,197), (⟨19, by decide⟩,178), (⟨21, by decide⟩,217), (⟨12, by decide⟩,72), (⟨1, by decide⟩,1), (⟨18, by decide⟩,160), (⟨17, by decide⟩,143), (⟨16, by decide⟩,127), (⟨6, by decide⟩,19), (⟨4, by decide⟩,9), (⟨11, by decide⟩,61), (⟨8, by decide⟩,33), (⟨15, by decide⟩,112), (⟨2, by decide⟩,3), (⟨14, by decide⟩,98), (⟨10, by decide⟩,51)]⟩,
  ⟨(269/45), [(⟨18, by decide⟩,160), (⟨3, by decide⟩,5), (⟨12, by decide⟩,72), (⟨9, by decide⟩,41), (⟨17, by decide⟩,143), (⟨16, by decide⟩,127), (⟨1, by decide⟩,1), (⟨11, by decide⟩,61), (⟨15, by decide⟩,112), (⟨6, by decide⟩,19), (⟨4, by decide⟩,9), (⟨8, by decide⟩,33), (⟨14, by decide⟩,98), (⟨2, by decide⟩,3), (⟨10, by decide⟩,51), (⟨13, by decide⟩,85), (⟨5, by decide⟩,14), (⟨7, by decide⟩,26), (⟨20, by decide⟩,198), (⟨21, by decide⟩,218), (⟨19, by decide⟩,179)]⟩,
  ⟨(37/6), [(⟨9, by decide⟩,41), (⟨3, by decide⟩,5), (⟨16, by decide⟩,127), (⟨15, by decide⟩,112), (⟨11, by decide⟩,61), (⟨1, by decide⟩,1), (⟨6, by decide⟩,19), (⟨8, by decide⟩,33), (⟨4, by decide⟩,9), (⟨14, by decide⟩,98), (⟨10, by decide⟩,51), (⟨2, by decide⟩,3), (⟨13, by decide⟩,85), (⟨21, by decide⟩,218), (⟨20, by decide⟩,198), (⟨19, by decide⟩,179), (⟨18, by decide⟩,161), (⟨7, by decide⟩,26), (⟨5, by decide⟩,14), (⟨17, by decide⟩,144), (⟨12, by decide⟩,73)]⟩,
  ⟨(157/24), [(⟨3, by decide⟩,5), (⟨15, by decide⟩,112), (⟨11, by decide⟩,61), (⟨1, by decide⟩,1), (⟨6, by decide⟩,19), (⟨14, by decide⟩,98), (⟨8, by decide⟩,33), (⟨4, by decide⟩,9), (⟨10, by decide⟩,51), (⟨21, by decide⟩,218), (⟨20, by decide⟩,198), (⟨13, by decide⟩,85), (⟨2, by decide⟩,3), (⟨19, by decide⟩,179), (⟨18, by decide⟩,161), (⟨17, by decide⟩,144), (⟨7, by decide⟩,26), (⟨5, by decide⟩,14), (⟨12, by decide⟩,73), (⟨9, by decide⟩,42), (⟨16, by decide⟩,128)]⟩,
  ⟨(314/45), [(⟨11, by decide⟩,61), (⟨14, by decide⟩,98), (⟨6, by decide⟩,19), (⟨8, by decide⟩,33), (⟨21, by decide⟩,218), (⟨20, by decide⟩,198), (⟨1, by decide⟩,1), (⟨19, by decide⟩,179), (⟨4, by decide⟩,9), (⟨13, by decide⟩,85), (⟨10, by decide⟩,51), (⟨18, by decide⟩,161), (⟨17, by decide⟩,144), (⟨2, by decide⟩,3), (⟨12, by decide⟩,73), (⟨16, by decide⟩,128), (⟨7, by decide⟩,26), (⟨5, by decide⟩,14), (⟨9, by decide⟩,42), (⟨15, by decide⟩,113), (⟨3, by decide⟩,6)]⟩,
  ⟨(43/6), [(⟨21, by decide⟩,218), (⟨20, by decide⟩,198), (⟨19, by decide⟩,179), (⟨8, by decide⟩,33), (⟨6, by decide⟩,19), (⟨18, by decide⟩,161), (⟨13, by decide⟩,85), (⟨1, by decide⟩,1), (⟨10, by decide⟩,51), (⟨4, by decide⟩,9), (⟨17, by decide⟩,144), (⟨16, by decide⟩,128), (⟨12, by decide⟩,73), (⟨2, by decide⟩,3), (⟨7, by decide⟩,26), (⟨9, by decide⟩,42), (⟨5, by decide⟩,14), (⟨15, by decide⟩,113), (⟨11, by decide⟩,62), (⟨3, by decide⟩,6), (⟨14, by decide⟩,99)]⟩,
  ⟨(428/57), [(⟨18, by decide⟩,161), (⟨8, by decide⟩,33), (⟨6, by decide⟩,19), (⟨13, by decide⟩,85), (⟨10, by decide⟩,51), (⟨17, by decide⟩,144), (⟨1, by decide⟩,1), (⟨4, by decide⟩,9), (⟨16, by decide⟩,128), (⟨12, by decide⟩,73), (⟨2, by decide⟩,3), (⟨7, by decide⟩,26), (⟨15, by decide⟩,113), (⟨9, by decide⟩,42), (⟨5, by decide⟩,14), (⟨11, by decide⟩,62), (⟨21, by decide⟩,219), (⟨14, by decide⟩,99), (⟨3, by decide⟩,6), (⟨20, by decide⟩,199), (⟨19, by decide⟩,180)]⟩,
  ⟨(359/45), [(⟨6, by decide⟩,19), (⟨10, by decide⟩,51), (⟨16, by decide⟩,128), (⟨4, by decide⟩,9), (⟨1, by decide⟩,1), (⟨12, by decide⟩,73), (⟨15, by decide⟩,113), (⟨7, by decide⟩,26), (⟨9, by decide⟩,42), (⟨2, by decide⟩,3), (⟨21, by decide⟩,219), (⟨20, by decide⟩,199), (⟨5, by decide⟩,14), (⟨14, by decide⟩,99), (⟨11, by decide⟩,62), (⟨19, by decide⟩,180), (⟨18, by decide⟩,162), (⟨3, by decide⟩,6), (⟨13, by decide⟩,86), (⟨17, by decide⟩,145), (⟨8, by decide⟩,34)]⟩,
  ⟨(503/60), [(⟨12, by decide⟩,73), (⟨4, by decide⟩,9), (⟨15, by decide⟩,113), (⟨21, by decide⟩,219), (⟨1, by decide⟩,1), (⟨20, by decide⟩,199), (⟨9, by decide⟩,42), (⟨7, by decide⟩,26), (⟨19, by decide⟩,180), (⟨14, by decide⟩,99), (⟨2, by decide⟩,3), (⟨11, by decide⟩,62), (⟨5, by decide⟩,14), (⟨18, by decide⟩,162), (⟨17, by decide⟩,145), (⟨13, by decide⟩,86), (⟨3, by decide⟩,6), (⟨8, by decide⟩,34), (⟨10, by decide⟩,52), (⟨16, by decide⟩,129), (⟨6, by decide⟩,20)]⟩,
  ⟨(419/48), [(⟨12, by decide⟩,73), (⟨21, by decide⟩,219), (⟨15, by decide⟩,113), (⟨20, by decide⟩,199), (⟨4, by decide⟩,9), (⟨1, by decide⟩,1), (⟨19, by decide⟩,180), (⟨9, by decide⟩,42), (⟨7, by decide⟩,26), (⟨14, by decide⟩,99), (⟨18, by decide⟩,162), (⟨11, by decide⟩,62), (⟨5, by decide⟩,14), (⟨2, by decide⟩,3), (⟨17, by decide⟩,145), (⟨13, by decide⟩,86), (⟨16, by decide⟩,129), (⟨3, by decide⟩,6), (⟨8, by decide⟩,34), (⟨10, by decide⟩,52), (⟨6, by decide⟩,20)]⟩,
  ⟨(515/57), [(⟨4, by decide⟩,9), (⟨14, by decide⟩,99), (⟨18, by decide⟩,162), (⟨9, by decide⟩,42), (⟨1, by decide⟩,1), (⟨7, by decide⟩,26), (⟨11, by decide⟩,62), (⟨17, by decide⟩,145), (⟨5, by decide⟩,14), (⟨2, by decide⟩,3), (⟨13, by decide⟩,86), (⟨16, by decide⟩,129), (⟨8, by decide⟩,34), (⟨10, by decide⟩,52), (⟨3, by decide⟩,6), (⟨21, by decide⟩,220), (⟨6, by decide⟩,20), (⟨15, by decide⟩,114), (⟨12, by decide⟩,74), (⟨20, by decide⟩,200), (⟨19, by decide⟩,181)]⟩
]
private theorem ramsey22Paths6Part1_checked :
    ramseyCellCheck 29 14 (17/3) (515/57) (⟨0, by decide⟩ : Fin 22) (227/48)
      ramsey22Paths6Part1 = true := by decide +kernel

private def ramsey22Paths6Part2 : List (RamseyCell 22) := [
  ⟨(395/42), [(⟨4, by decide⟩,9), (⟨9, by decide⟩,42), (⟨11, by decide⟩,62), (⟨17, by decide⟩,145), (⟨7, by decide⟩,26), (⟨1, by decide⟩,1), (⟨13, by decide⟩,86), (⟨5, by decide⟩,14), (⟨16, by decide⟩,129), (⟨2, by decide⟩,3), (⟨21, by decide⟩,220), (⟨10, by decide⟩,52), (⟨8, by decide⟩,34), (⟨20, by decide⟩,200), (⟨15, by decide⟩,114), (⟨3, by decide⟩,6), (⟨12, by decide⟩,74), (⟨6, by decide⟩,20), (⟨19, by decide⟩,181), (⟨18, by decide⟩,163), (⟨14, by decide⟩,100)]⟩,
  ⟨(467/48), [(⟨11, by decide⟩,62), (⟨7, by decide⟩,26), (⟨1, by decide⟩,1), (⟨13, by decide⟩,86), (⟨16, by decide⟩,129), (⟨21, by decide⟩,220), (⟨5, by decide⟩,14), (⟨2, by decide⟩,3), (⟨20, by decide⟩,200), (⟨10, by decide⟩,52), (⟨8, by decide⟩,34), (⟨15, by decide⟩,114), (⟨19, by decide⟩,181), (⟨12, by decide⟩,74), (⟨6, by decide⟩,20), (⟨3, by decide⟩,6), (⟨18, by decide⟩,163), (⟨14, by decide⟩,100), (⟨17, by decide⟩,146), (⟨4, by decide⟩,10), (⟨9, by decide⟩,43)]⟩,
  ⟨(572/57), [(⟨16, by decide⟩,129), (⟨13, by decide⟩,86), (⟨21, by decide⟩,220), (⟨20, by decide⟩,200), (⟨1, by decide⟩,1), (⟨5, by decide⟩,14), (⟨15, by decide⟩,114), (⟨19, by decide⟩,181), (⟨10, by decide⟩,52), (⟨2, by decide⟩,3), (⟨8, by decide⟩,34), (⟨12, by decide⟩,74), (⟨18, by decide⟩,163), (⟨6, by decide⟩,20), (⟨3, by decide⟩,6), (⟨14, by decide⟩,100), (⟨17, by decide⟩,146), (⟨9, by decide⟩,43), (⟨11, by decide⟩,63), (⟨4, by decide⟩,10), (⟨7, by decide⟩,27)]⟩,
  ⟨(220/21), [(⟨19, by decide⟩,181), (⟨15, by decide⟩,114), (⟨1, by decide⟩,1), (⟨5, by decide⟩,14), (⟨10, by decide⟩,52), (⟨18, by decide⟩,163), (⟨12, by decide⟩,74), (⟨8, by decide⟩,34), (⟨2, by decide⟩,3), (⟨14, by decide⟩,100), (⟨17, by decide⟩,146), (⟨6, by decide⟩,20), (⟨3, by decide⟩,6), (⟨11, by decide⟩,63), (⟨21, by decide⟩,221), (⟨9, by decide⟩,43), (⟨16, by decide⟩,130), (⟨13, by decide⟩,87), (⟨4, by decide⟩,10), (⟨20, by decide⟩,201), (⟨7, by decide⟩,27)]⟩,
  ⟨(295/27), [(⟨10, by decide⟩,52), (⟨12, by decide⟩,74), (⟨5, by decide⟩,14), (⟨8, by decide⟩,34), (⟨1, by decide⟩,1), (⟨17, by decide⟩,146), (⟨14, by decide⟩,100), (⟨21, by decide⟩,221), (⟨2, by decide⟩,3), (⟨6, by decide⟩,20), (⟨16, by decide⟩,130), (⟨20, by decide⟩,201), (⟨11, by decide⟩,63), (⟨3, by decide⟩,6), (⟨9, by decide⟩,43), (⟨13, by decide⟩,87), (⟨19, by decide⟩,182), (⟨7, by decide⟩,27), (⟨4, by decide⟩,10), (⟨15, by decide⟩,115), (⟨18, by decide⟩,164)]⟩,
  ⟨(629/57), [(⟨12, by decide⟩,74), (⟨5, by decide⟩,14), (⟨8, by decide⟩,34), (⟨1, by decide⟩,1), (⟨17, by decide⟩,146), (⟨14, by decide⟩,100), (⟨21, by decide⟩,221), (⟨2, by decide⟩,3), (⟨6, by decide⟩,20), (⟨20, by decide⟩,201), (⟨16, by decide⟩,130), (⟨11, by decide⟩,63), (⟨3, by decide⟩,6), (⟨9, by decide⟩,43), (⟨13, by decide⟩,87), (⟨19, by decide⟩,182), (⟨7, by decide⟩,27), (⟨4, by decide⟩,10), (⟨15, by decide⟩,115), (⟨18, by decide⟩,164), (⟨10, by decide⟩,53)]⟩,
  ⟨(277/24), [(⟨1, by decide⟩,1), (⟨20, by decide⟩,201), (⟨16, by decide⟩,130), (⟨6, by decide⟩,20), (⟨2, by decide⟩,3), (⟨11, by decide⟩,63), (⟨19, by decide⟩,182), (⟨13, by decide⟩,87), (⟨9, by decide⟩,43), (⟨3, by decide⟩,6), (⟨15, by decide⟩,115), (⟨18, by decide⟩,164), (⟨7, by decide⟩,27), (⟨4, by decide⟩,10), (⟨12, by decide⟩,75), (⟨10, by decide⟩,53), (⟨17, by decide⟩,147), (⟨14, by decide⟩,101), (⟨21, by decide⟩,222), (⟨5, by decide⟩,15), (⟨8, by decide⟩,35)]⟩,
  ⟨(107/9), [(⟨19, by decide⟩,182), (⟨1, by decide⟩,1), (⟨11, by decide⟩,63), (⟨13, by decide⟩,87), (⟨6, by decide⟩,20), (⟨2, by decide⟩,3), (⟨9, by decide⟩,43), (⟨18, by decide⟩,164), (⟨15, by decide⟩,115), (⟨3, by decide⟩,6), (⟨7, by decide⟩,27), (⟨17, by decide⟩,147), (⟨21, by decide⟩,222), (⟨12, by decide⟩,75), (⟨4, by decide⟩,10), (⟨10, by decide⟩,53), (⟨14, by decide⟩,101), (⟨20, by decide⟩,202), (⟨8, by decide⟩,35), (⟨5, by decide⟩,15), (⟨16, by decide⟩,131)]⟩,
  ⟨(217/18), [(⟨11, by decide⟩,63), (⟨13, by decide⟩,87), (⟨1, by decide⟩,1), (⟨6, by decide⟩,20), (⟨9, by decide⟩,43), (⟨18, by decide⟩,164), (⟨15, by decide⟩,115), (⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨7, by decide⟩,27), (⟨21, by decide⟩,222), (⟨17, by decide⟩,147), (⟨12, by decide⟩,75), (⟨10, by decide⟩,53), (⟨4, by decide⟩,10), (⟨14, by decide⟩,101), (⟨20, by decide⟩,202), (⟨8, by decide⟩,35), (⟨16, by decide⟩,131), (⟨5, by decide⟩,15), (⟨19, by decide⟩,183)]⟩,
  ⟨(677/54), [(⟨15, by decide⟩,115), (⟨6, by decide⟩,20), (⟨9, by decide⟩,43), (⟨1, by decide⟩,1), (⟨2, by decide⟩,3), (⟨21, by decide⟩,222), (⟨17, by decide⟩,147), (⟨7, by decide⟩,27), (⟨3, by decide⟩,6), (⟨12, by decide⟩,75), (⟨20, by decide⟩,202), (⟨14, by decide⟩,101), (⟨10, by decide⟩,53), (⟨4, by decide⟩,10), (⟨16, by decide⟩,131), (⟨19, by decide⟩,183), (⟨8, by decide⟩,35), (⟨5, by decide⟩,15), (⟨13, by decide⟩,88), (⟨11, by decide⟩,64), (⟨18, by decide⟩,165)]⟩,
  ⟨(116/9), [(⟨1, by decide⟩,1), (⟨20, by decide⟩,202), (⟨2, by decide⟩,3), (⟨12, by decide⟩,75), (⟨14, by decide⟩,101), (⟨7, by decide⟩,27), (⟨10, by decide⟩,53), (⟨3, by decide⟩,6), (⟨19, by decide⟩,183), (⟨16, by decide⟩,131), (⟨4, by decide⟩,10), (⟨8, by decide⟩,35), (⟨18, by decide⟩,165), (⟨13, by decide⟩,88), (⟨5, by decide⟩,15), (⟨11, by decide⟩,64), (⟨15, by decide⟩,116), (⟨21, by decide⟩,223), (⟨9, by decide⟩,44), (⟨6, by decide⟩,21), (⟨17, by decide⟩,148)]⟩,
  ⟨(235/18), [(⟨20, by decide⟩,202), (⟨1, by decide⟩,1), (⟨12, by decide⟩,75), (⟨14, by decide⟩,101), (⟨2, by decide⟩,3), (⟨7, by decide⟩,27), (⟨10, by decide⟩,53), (⟨19, by decide⟩,183), (⟨16, by decide⟩,131), (⟨3, by decide⟩,6), (⟨4, by decide⟩,10), (⟨8, by decide⟩,35), (⟨18, by decide⟩,165), (⟨13, by decide⟩,88), (⟨11, by decide⟩,64), (⟨5, by decide⟩,15), (⟨15, by decide⟩,116), (⟨21, by decide⟩,223), (⟨9, by decide⟩,44), (⟨17, by decide⟩,148), (⟨6, by decide⟩,21)]⟩
]
private theorem ramsey22Paths6Part2_checked :
    ramseyCellCheck 29 14 (17/3) (235/18) (⟨0, by decide⟩ : Fin 22) (515/57)
      ramsey22Paths6Part2 = true := by decide +kernel

private def ramsey22Paths6Part3 : List (RamseyCell 22) := [
  ⟨(407/30), [(⟨1, by decide⟩,1), (⟨16, by decide⟩,131), (⟨7, by decide⟩,27), (⟨10, by decide⟩,53), (⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨18, by decide⟩,165), (⟨8, by decide⟩,35), (⟨4, by decide⟩,10), (⟨13, by decide⟩,88), (⟨21, by decide⟩,223), (⟨15, by decide⟩,116), (⟨11, by decide⟩,64), (⟨5, by decide⟩,15), (⟨17, by decide⟩,148), (⟨20, by decide⟩,203), (⟨9, by decide⟩,44), (⟨6, by decide⟩,21), (⟨14, by decide⟩,102), (⟨12, by decide⟩,76), (⟨19, by decide⟩,184)]⟩,
  ⟨(125/9), [(⟨7, by decide⟩,27), (⟨1, by decide⟩,1), (⟨18, by decide⟩,165), (⟨2, by decide⟩,3), (⟨21, by decide⟩,223), (⟨3, by decide⟩,6), (⟨13, by decide⟩,88), (⟨15, by decide⟩,116), (⟨8, by decide⟩,35), (⟨4, by decide⟩,10), (⟨11, by decide⟩,64), (⟨20, by decide⟩,203), (⟨17, by decide⟩,148), (⟨5, by decide⟩,15), (⟨9, by decide⟩,44), (⟨19, by decide⟩,184), (⟨14, by decide⟩,102), (⟨6, by decide⟩,21), (⟨12, by decide⟩,76), (⟨16, by decide⟩,132), (⟨10, by decide⟩,54)]⟩,
  ⟨(128/9), [(⟨1, by decide⟩,1), (⟨2, by decide⟩,3), (⟨13, by decide⟩,88), (⟨15, by decide⟩,116), (⟨3, by decide⟩,6), (⟨8, by decide⟩,35), (⟨20, by decide⟩,203), (⟨11, by decide⟩,64), (⟨17, by decide⟩,148), (⟨4, by decide⟩,10), (⟨5, by decide⟩,15), (⟨9, by decide⟩,44), (⟨19, by decide⟩,184), (⟨14, by decide⟩,102), (⟨12, by decide⟩,76), (⟨16, by decide⟩,132), (⟨6, by decide⟩,21), (⟨10, by decide⟩,54), (⟨18, by decide⟩,166), (⟨7, by decide⟩,28), (⟨21, by decide⟩,224)]⟩,
  ⟨(437/30), [(⟨20, by decide⟩,203), (⟨1, by decide⟩,1), (⟨2, by decide⟩,3), (⟨17, by decide⟩,148), (⟨8, by decide⟩,35), (⟨11, by decide⟩,64), (⟨3, by decide⟩,6), (⟨4, by decide⟩,10), (⟨19, by decide⟩,184), (⟨9, by decide⟩,44), (⟨5, by decide⟩,15), (⟨14, by decide⟩,102), (⟨16, by decide⟩,132), (⟨12, by decide⟩,76), (⟨6, by decide⟩,21), (⟨18, by decide⟩,166), (⟨21, by decide⟩,224), (⟨10, by decide⟩,54), (⟨7, by decide⟩,28), (⟨15, by decide⟩,117), (⟨13, by decide⟩,89)]⟩,
  ⟨(134/9), [(⟨1, by decide⟩,1), (⟨8, by decide⟩,35), (⟨2, by decide⟩,3), (⟨19, by decide⟩,184), (⟨3, by decide⟩,6), (⟨4, by decide⟩,10), (⟨14, by decide⟩,102), (⟨16, by decide⟩,132), (⟨9, by decide⟩,44), (⟨12, by decide⟩,76), (⟨5, by decide⟩,15), (⟨21, by decide⟩,224), (⟨18, by decide⟩,166), (⟨6, by decide⟩,21), (⟨10, by decide⟩,54), (⟨20, by decide⟩,204), (⟨15, by decide⟩,117), (⟨7, by decide⟩,28), (⟨13, by decide⟩,89), (⟨17, by decide⟩,149), (⟨11, by decide⟩,65)]⟩,
  ⟨(596/39), [(⟨1, by decide⟩,1), (⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨14, by decide⟩,102), (⟨16, by decide⟩,132), (⟨4, by decide⟩,10), (⟨9, by decide⟩,44), (⟨21, by decide⟩,224), (⟨12, by decide⟩,76), (⟨18, by decide⟩,166), (⟨5, by decide⟩,15), (⟨6, by decide⟩,21), (⟨10, by decide⟩,54), (⟨20, by decide⟩,204), (⟨15, by decide⟩,117), (⟨13, by decide⟩,89), (⟨17, by decide⟩,149), (⟨7, by decide⟩,28), (⟨11, by decide⟩,65), (⟨19, by decide⟩,185), (⟨8, by decide⟩,36)]⟩,
  ⟨(142/9), [(⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨12, by decide⟩,76), (⟨9, by decide⟩,44), (⟨4, by decide⟩,10), (⟨20, by decide⟩,204), (⟨5, by decide⟩,15), (⟨15, by decide⟩,117), (⟨10, by decide⟩,54), (⟨17, by decide⟩,149), (⟨6, by decide⟩,21), (⟨13, by decide⟩,89), (⟨19, by decide⟩,185), (⟨7, by decide⟩,28), (⟨11, by decide⟩,65), (⟨8, by decide⟩,36), (⟨16, by decide⟩,133), (⟨21, by decide⟩,225), (⟨14, by decide⟩,103), (⟨18, by decide⟩,167), (⟨1, by decide⟩,2)]⟩,
  ⟨(287/18), [(⟨3, by decide⟩,6), (⟨4, by decide⟩,10), (⟨15, by decide⟩,117), (⟨17, by decide⟩,149), (⟨5, by decide⟩,15), (⟨10, by decide⟩,54), (⟨13, by decide⟩,89), (⟨19, by decide⟩,185), (⟨6, by decide⟩,21), (⟨7, by decide⟩,28), (⟨11, by decide⟩,65), (⟨21, by decide⟩,225), (⟨16, by decide⟩,133), (⟨14, by decide⟩,103), (⟨8, by decide⟩,36), (⟨18, by decide⟩,167), (⟨12, by decide⟩,77), (⟨20, by decide⟩,205), (⟨1, by decide⟩,2), (⟨2, by decide⟩,4), (⟨9, by decide⟩,45)]⟩,
  ⟨(491/30), [(⟨4, by decide⟩,10), (⟨17, by decide⟩,149), (⟨15, by decide⟩,117), (⟨5, by decide⟩,15), (⟨10, by decide⟩,54), (⟨19, by decide⟩,185), (⟨13, by decide⟩,89), (⟨6, by decide⟩,21), (⟨7, by decide⟩,28), (⟨21, by decide⟩,225), (⟨11, by decide⟩,65), (⟨16, by decide⟩,133), (⟨18, by decide⟩,167), (⟨14, by decide⟩,103), (⟨8, by decide⟩,36), (⟨20, by decide⟩,205), (⟨12, by decide⟩,77), (⟨9, by decide⟩,45), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨3, by decide⟩,7)]⟩,
  ⟨(151/9), [(⟨4, by decide⟩,10), (⟨13, by decide⟩,89), (⟨10, by decide⟩,54), (⟨5, by decide⟩,15), (⟨21, by decide⟩,225), (⟨6, by decide⟩,21), (⟨16, by decide⟩,133), (⟨11, by decide⟩,65), (⟨18, by decide⟩,167), (⟨7, by decide⟩,28), (⟨14, by decide⟩,103), (⟨20, by decide⟩,205), (⟨8, by decide⟩,36), (⟨12, by decide⟩,77), (⟨9, by decide⟩,45), (⟨17, by decide⟩,150), (⟨15, by decide⟩,118), (⟨19, by decide⟩,186), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨3, by decide⟩,7)]⟩,
  ⟨(305/18), [(⟨5, by decide⟩,15), (⟨16, by decide⟩,133), (⟨18, by decide⟩,167), (⟨6, by decide⟩,21), (⟨11, by decide⟩,65), (⟨14, by decide⟩,103), (⟨20, by decide⟩,205), (⟨7, by decide⟩,28), (⟨8, by decide⟩,36), (⟨12, by decide⟩,77), (⟨17, by decide⟩,150), (⟨15, by decide⟩,118), (⟨9, by decide⟩,45), (⟨19, by decide⟩,186), (⟨13, by decide⟩,90), (⟨21, by decide⟩,226), (⟨2, by decide⟩,4), (⟨3, by decide⟩,7), (⟨10, by decide⟩,55), (⟨1, by decide⟩,2), (⟨4, by decide⟩,11)]⟩,
  ⟨(368/21), [(⟨6, by decide⟩,21), (⟨11, by decide⟩,65), (⟨20, by decide⟩,205), (⟨14, by decide⟩,103), (⟨7, by decide⟩,28), (⟨8, by decide⟩,36), (⟨12, by decide⟩,77), (⟨17, by decide⟩,150), (⟨19, by decide⟩,186), (⟨15, by decide⟩,118), (⟨9, by decide⟩,45), (⟨21, by decide⟩,226), (⟨13, by decide⟩,90), (⟨10, by decide⟩,55), (⟨3, by decide⟩,7), (⟨2, by decide⟩,4), (⟨4, by decide⟩,11), (⟨1, by decide⟩,2), (⟨18, by decide⟩,168), (⟨16, by decide⟩,134), (⟨5, by decide⟩,16)]⟩
]
private theorem ramsey22Paths6Part3_checked :
    ramseyCellCheck 29 14 (17/3) (368/21) (⟨0, by decide⟩ : Fin 22) (235/18)
      ramsey22Paths6Part3 = true := by decide +kernel

private def ramsey22Paths6Part4 : List (RamseyCell 22) := [
  ⟨(161/9), [(⟨7, by decide⟩,28), (⟨17, by decide⟩,150), (⟨19, by decide⟩,186), (⟨12, by decide⟩,77), (⟨15, by decide⟩,118), (⟨8, by decide⟩,36), (⟨21, by decide⟩,226), (⟨9, by decide⟩,45), (⟨13, by decide⟩,90), (⟨18, by decide⟩,168), (⟨10, by decide⟩,55), (⟨16, by decide⟩,134), (⟨20, by decide⟩,206), (⟨14, by decide⟩,104), (⟨3, by decide⟩,7), (⟨4, by decide⟩,11), (⟨2, by decide⟩,4), (⟨11, by decide⟩,66), (⟨5, by decide⟩,16), (⟨1, by decide⟩,2), (⟨6, by decide⟩,22)]⟩,
  ⟨(389/21), [(⟨15, by decide⟩,118), (⟨8, by decide⟩,36), (⟨9, by decide⟩,45), (⟨13, by decide⟩,90), (⟨18, by decide⟩,168), (⟨20, by decide⟩,206), (⟨16, by decide⟩,134), (⟨10, by decide⟩,55), (⟨14, by decide⟩,104), (⟨11, by decide⟩,66), (⟨4, by decide⟩,11), (⟨3, by decide⟩,7), (⟨5, by decide⟩,16), (⟨2, by decide⟩,4), (⟨19, by decide⟩,187), (⟨17, by decide⟩,151), (⟨6, by decide⟩,22), (⟨1, by decide⟩,2), (⟨7, by decide⟩,29), (⟨21, by decide⟩,227), (⟨12, by decide⟩,78)]⟩,
  ⟨(341/18), [(⟨13, by decide⟩,90), (⟨16, by decide⟩,134), (⟨9, by decide⟩,45), (⟨10, by decide⟩,55), (⟨14, by decide⟩,104), (⟨19, by decide⟩,187), (⟨11, by decide⟩,66), (⟨17, by decide⟩,151), (⟨21, by decide⟩,227), (⟨15, by decide⟩,119), (⟨4, by decide⟩,11), (⟨5, by decide⟩,16), (⟨3, by decide⟩,7), (⟨12, by decide⟩,78), (⟨6, by decide⟩,22), (⟨2, by decide⟩,4), (⟨7, by decide⟩,29), (⟨1, by decide⟩,2), (⟨8, by decide⟩,37), (⟨18, by decide⟩,169), (⟨20, by decide⟩,207)]⟩,
  ⟨(410/21), [(⟨10, by decide⟩,55), (⟨14, by decide⟩,104), (⟨19, by decide⟩,187), (⟨21, by decide⟩,227), (⟨17, by decide⟩,151), (⟨11, by decide⟩,66), (⟨15, by decide⟩,119), (⟨12, by decide⟩,78), (⟨5, by decide⟩,16), (⟨4, by decide⟩,11), (⟨6, by decide⟩,22), (⟨3, by decide⟩,7), (⟨20, by decide⟩,207), (⟨18, by decide⟩,169), (⟨7, by decide⟩,29), (⟨2, by decide⟩,4), (⟨8, by decide⟩,37), (⟨13, by decide⟩,91), (⟨1, by decide⟩,2), (⟨16, by decide⟩,135), (⟨9, by decide⟩,46)]⟩,
  ⟨(119/6), [(⟨11, by decide⟩,66), (⟨15, by decide⟩,119), (⟨20, by decide⟩,207), (⟨12, by decide⟩,78), (⟨18, by decide⟩,169), (⟨16, by decide⟩,135), (⟨5, by decide⟩,16), (⟨6, by decide⟩,22), (⟨4, by decide⟩,11), (⟨13, by decide⟩,91), (⟨7, by decide⟩,29), (⟨3, by decide⟩,7), (⟨8, by decide⟩,37), (⟨2, by decide⟩,4), (⟨9, by decide⟩,46), (⟨19, by decide⟩,188), (⟨21, by decide⟩,228), (⟨1, by decide⟩,2), (⟨14, by decide⟩,105), (⟨17, by decide⟩,152), (⟨10, by decide⟩,56)]⟩,
  ⟨(301/15), [(⟨11, by decide⟩,66), (⟨15, by decide⟩,119), (⟨20, by decide⟩,207), (⟨18, by decide⟩,169), (⟨12, by decide⟩,78), (⟨16, by decide⟩,135), (⟨5, by decide⟩,16), (⟨6, by decide⟩,22), (⟨13, by decide⟩,91), (⟨4, by decide⟩,11), (⟨7, by decide⟩,29), (⟨3, by decide⟩,7), (⟨8, by decide⟩,37), (⟨2, by decide⟩,4), (⟨19, by decide⟩,188), (⟨21, by decide⟩,228), (⟨9, by decide⟩,46), (⟨14, by decide⟩,105), (⟨1, by decide⟩,2), (⟨17, by decide⟩,152), (⟨10, by decide⟩,56)]⟩,
  ⟨(556/27), [(⟨12, by decide⟩,78), (⟨16, by decide⟩,135), (⟨13, by decide⟩,91), (⟨21, by decide⟩,228), (⟨6, by decide⟩,22), (⟨5, by decide⟩,16), (⟨19, by decide⟩,188), (⟨7, by decide⟩,29), (⟨4, by decide⟩,11), (⟨8, by decide⟩,37), (⟨3, by decide⟩,7), (⟨14, by decide⟩,105), (⟨17, by decide⟩,152), (⟨9, by decide⟩,46), (⟨2, by decide⟩,4), (⟨10, by decide⟩,56), (⟨1, by decide⟩,2), (⟨15, by decide⟩,120), (⟨11, by decide⟩,67), (⟨20, by decide⟩,208), (⟨18, by decide⟩,170)]⟩,
  ⟨(125/6), [(⟨21, by decide⟩,228), (⟨13, by decide⟩,91), (⟨19, by decide⟩,188), (⟨17, by decide⟩,152), (⟨6, by decide⟩,22), (⟨7, by decide⟩,29), (⟨5, by decide⟩,16), (⟨14, by decide⟩,105), (⟨8, by decide⟩,37), (⟨4, by decide⟩,11), (⟨9, by decide⟩,46), (⟨3, by decide⟩,7), (⟨10, by decide⟩,56), (⟨20, by decide⟩,208), (⟨2, by decide⟩,4), (⟨15, by decide⟩,120), (⟨18, by decide⟩,170), (⟨11, by decide⟩,67), (⟨1, by decide⟩,2), (⟨12, by decide⟩,79), (⟨16, by decide⟩,136)]⟩,
  ⟨(316/15), [(⟨13, by decide⟩,91), (⟨17, by decide⟩,152), (⟨14, by decide⟩,105), (⟨6, by decide⟩,22), (⟨7, by decide⟩,29), (⟨5, by decide⟩,16), (⟨8, by decide⟩,37), (⟨4, by decide⟩,11), (⟨9, by decide⟩,46), (⟨20, by decide⟩,208), (⟨3, by decide⟩,7), (⟨10, by decide⟩,56), (⟨15, by decide⟩,120), (⟨18, by decide⟩,170), (⟨2, by decide⟩,4), (⟨11, by decide⟩,67), (⟨1, by decide⟩,2), (⟨12, by decide⟩,79), (⟨16, by decide⟩,136), (⟨21, by decide⟩,229), (⟨19, by decide⟩,189)]⟩,
  ⟨(836/39), [(⟨17, by decide⟩,152), (⟨14, by decide⟩,105), (⟨7, by decide⟩,29), (⟨6, by decide⟩,22), (⟨8, by decide⟩,37), (⟨5, by decide⟩,16), (⟨20, by decide⟩,208), (⟨9, by decide⟩,46), (⟨4, by decide⟩,11), (⟨10, by decide⟩,56), (⟨15, by decide⟩,120), (⟨3, by decide⟩,7), (⟨18, by decide⟩,170), (⟨11, by decide⟩,67), (⟨2, by decide⟩,4), (⟨12, by decide⟩,79), (⟨16, by decide⟩,136), (⟨1, by decide⟩,2), (⟨21, by decide⟩,229), (⟨19, by decide⟩,189), (⟨13, by decide⟩,92)]⟩,
  ⟨(848/39), [(⟨20, by decide⟩,208), (⟨7, by decide⟩,29), (⟨8, by decide⟩,37), (⟨6, by decide⟩,22), (⟨9, by decide⟩,46), (⟨5, by decide⟩,16), (⟨18, by decide⟩,170), (⟨15, by decide⟩,120), (⟨10, by decide⟩,56), (⟨4, by decide⟩,11), (⟨11, by decide⟩,67), (⟨3, by decide⟩,7), (⟨21, by decide⟩,229), (⟨16, by decide⟩,136), (⟨12, by decide⟩,79), (⟨2, by decide⟩,4), (⟨19, by decide⟩,189), (⟨13, by decide⟩,92), (⟨1, by decide⟩,2), (⟨17, by decide⟩,153), (⟨14, by decide⟩,106)]⟩,
  ⟨(460/21), [(⟨18, by decide⟩,170), (⟨7, by decide⟩,29), (⟨8, by decide⟩,37), (⟨15, by decide⟩,120), (⟨6, by decide⟩,22), (⟨9, by decide⟩,46), (⟨5, by decide⟩,16), (⟨10, by decide⟩,56), (⟨4, by decide⟩,11), (⟨21, by decide⟩,229), (⟨11, by decide⟩,67), (⟨16, by decide⟩,136), (⟨3, by decide⟩,7), (⟨19, by decide⟩,189), (⟨12, by decide⟩,79), (⟨2, by decide⟩,4), (⟨13, by decide⟩,92), (⟨17, by decide⟩,153), (⟨1, by decide⟩,2), (⟨20, by decide⟩,209), (⟨14, by decide⟩,106)]⟩
]
private theorem ramsey22Paths6Part4_checked :
    ramseyCellCheck 29 14 (17/3) (460/21) (⟨0, by decide⟩ : Fin 22) (368/21)
      ramsey22Paths6Part4 = true := by decide +kernel

private def ramsey22Paths6Part5 : List (RamseyCell 22) := [
  ⟨(331/15), [(⟨15, by decide⟩,120), (⟨7, by decide⟩,29), (⟨8, by decide⟩,37), (⟨6, by decide⟩,22), (⟨9, by decide⟩,46), (⟨5, by decide⟩,16), (⟨10, by decide⟩,56), (⟨21, by decide⟩,229), (⟨4, by decide⟩,11), (⟨11, by decide⟩,67), (⟨16, by decide⟩,136), (⟨19, by decide⟩,189), (⟨3, by decide⟩,7), (⟨12, by decide⟩,79), (⟨2, by decide⟩,4), (⟨13, by decide⟩,92), (⟨17, by decide⟩,153), (⟨20, by decide⟩,209), (⟨1, by decide⟩,2), (⟨14, by decide⟩,106), (⟨18, by decide⟩,171)]⟩,
  ⟨(875/39), [(⟨6, by decide⟩,22), (⟨10, by decide⟩,56), (⟨5, by decide⟩,16), (⟨16, by decide⟩,136), (⟨11, by decide⟩,67), (⟨19, by decide⟩,189), (⟨4, by decide⟩,11), (⟨12, by decide⟩,79), (⟨3, by decide⟩,7), (⟨13, by decide⟩,92), (⟨17, by decide⟩,153), (⟨2, by decide⟩,4), (⟨20, by decide⟩,209), (⟨14, by decide⟩,106), (⟨1, by decide⟩,2), (⟨18, by decide⟩,171), (⟨15, by decide⟩,121), (⟨8, by decide⟩,38), (⟨7, by decide⟩,30), (⟨9, by decide⟩,47), (⟨21, by decide⟩,230)]⟩,
  ⟨(887/39), [(⟨11, by decide⟩,67), (⟨5, by decide⟩,16), (⟨12, by decide⟩,79), (⟨4, by decide⟩,11), (⟨17, by decide⟩,153), (⟨13, by decide⟩,92), (⟨3, by decide⟩,7), (⟨20, by decide⟩,209), (⟨14, by decide⟩,106), (⟨2, by decide⟩,4), (⟨18, by decide⟩,171), (⟨15, by decide⟩,121), (⟨1, by decide⟩,2), (⟨21, by decide⟩,230), (⟨8, by decide⟩,38), (⟨9, by decide⟩,47), (⟨7, by decide⟩,30), (⟨10, by decide⟩,57), (⟨6, by decide⟩,23), (⟨19, by decide⟩,190), (⟨16, by decide⟩,137)]⟩,
  ⟨(481/21), [(⟨12, by decide⟩,79), (⟨17, by decide⟩,153), (⟨4, by decide⟩,11), (⟨20, by decide⟩,209), (⟨13, by decide⟩,92), (⟨3, by decide⟩,7), (⟨14, by decide⟩,106), (⟨18, by decide⟩,171), (⟨2, by decide⟩,4), (⟨21, by decide⟩,230), (⟨15, by decide⟩,121), (⟨1, by decide⟩,2), (⟨19, by decide⟩,190), (⟨8, by decide⟩,38), (⟨9, by decide⟩,47), (⟨16, by decide⟩,137), (⟨7, by decide⟩,30), (⟨10, by decide⟩,57), (⟨6, by decide⟩,23), (⟨11, by decide⟩,68), (⟨5, by decide⟩,17)]⟩,
  ⟨(346/15), [(⟨17, by decide⟩,153), (⟨20, by decide⟩,209), (⟨4, by decide⟩,11), (⟨13, by decide⟩,92), (⟨3, by decide⟩,7), (⟨14, by decide⟩,106), (⟨18, by decide⟩,171), (⟨21, by decide⟩,230), (⟨2, by decide⟩,4), (⟨15, by decide⟩,121), (⟨19, by decide⟩,190), (⟨1, by decide⟩,2), (⟨16, by decide⟩,137), (⟨8, by decide⟩,38), (⟨9, by decide⟩,47), (⟨7, by decide⟩,30), (⟨10, by decide⟩,57), (⟨6, by decide⟩,23), (⟨11, by decide⟩,68), (⟨5, by decide⟩,17), (⟨12, by decide⟩,80)]⟩,
  ⟨(914/39), [(⟨4, by decide⟩,11), (⟨14, by decide⟩,106), (⟨18, by decide⟩,171), (⟨3, by decide⟩,7), (⟨21, by decide⟩,230), (⟨15, by decide⟩,121), (⟨2, by decide⟩,4), (⟨19, by decide⟩,190), (⟨16, by decide⟩,137), (⟨9, by decide⟩,47), (⟨8, by decide⟩,38), (⟨10, by decide⟩,57), (⟨1, by decide⟩,2), (⟨7, by decide⟩,30), (⟨11, by decide⟩,68), (⟨6, by decide⟩,23), (⟨17, by decide⟩,154), (⟨12, by decide⟩,80), (⟨20, by decide⟩,210), (⟨5, by decide⟩,17), (⟨13, by decide⟩,93)]⟩,
  ⟨(214/9), [(⟨4, by decide⟩,11), (⟨21, by decide⟩,230), (⟨15, by decide⟩,121), (⟨3, by decide⟩,7), (⟨19, by decide⟩,190), (⟨16, by decide⟩,137), (⟨2, by decide⟩,4), (⟨9, by decide⟩,47), (⟨10, by decide⟩,57), (⟨8, by decide⟩,38), (⟨20, by decide⟩,210), (⟨11, by decide⟩,68), (⟨7, by decide⟩,30), (⟨17, by decide⟩,154), (⟨1, by decide⟩,2), (⟨12, by decide⟩,80), (⟨6, by decide⟩,23), (⟨13, by decide⟩,93), (⟨5, by decide⟩,17), (⟨18, by decide⟩,172), (⟨14, by decide⟩,107)]⟩,
  ⟨(502/21), [(⟨21, by decide⟩,230), (⟨4, by decide⟩,11), (⟨15, by decide⟩,121), (⟨3, by decide⟩,7), (⟨19, by decide⟩,190), (⟨16, by decide⟩,137), (⟨2, by decide⟩,4), (⟨9, by decide⟩,47), (⟨10, by decide⟩,57), (⟨8, by decide⟩,38), (⟨20, by decide⟩,210), (⟨11, by decide⟩,68), (⟨17, by decide⟩,154), (⟨7, by decide⟩,30), (⟨1, by decide⟩,2), (⟨12, by decide⟩,80), (⟨6, by decide⟩,23), (⟨13, by decide⟩,93), (⟨5, by decide⟩,17), (⟨18, by decide⟩,172), (⟨14, by decide⟩,107)]⟩,
  ⟨(577/24), [(⟨15, by decide⟩,121), (⟨19, by decide⟩,190), (⟨3, by decide⟩,7), (⟨16, by decide⟩,137), (⟨20, by decide⟩,210), (⟨2, by decide⟩,4), (⟨17, by decide⟩,154), (⟨9, by decide⟩,47), (⟨10, by decide⟩,57), (⟨8, by decide⟩,38), (⟨11, by decide⟩,68), (⟨7, by decide⟩,30), (⟨12, by decide⟩,80), (⟨6, by decide⟩,23), (⟨1, by decide⟩,2), (⟨13, by decide⟩,93), (⟨18, by decide⟩,172), (⟨21, by decide⟩,231), (⟨5, by decide⟩,17), (⟨14, by decide⟩,107), (⟨4, by decide⟩,12)]⟩,
  ⟨(953/39), [(⟨16, by decide⟩,137), (⟨3, by decide⟩,7), (⟨20, by decide⟩,210), (⟨17, by decide⟩,154), (⟨10, by decide⟩,57), (⟨2, by decide⟩,4), (⟨9, by decide⟩,47), (⟨11, by decide⟩,68), (⟨8, by decide⟩,38), (⟨12, by decide⟩,80), (⟨7, by decide⟩,30), (⟨13, by decide⟩,93), (⟨18, by decide⟩,172), (⟨21, by decide⟩,231), (⟨6, by decide⟩,23), (⟨1, by decide⟩,2), (⟨14, by decide⟩,107), (⟨5, by decide⟩,17), (⟨15, by decide⟩,122), (⟨19, by decide⟩,191), (⟨4, by decide⟩,12)]⟩,
  ⟨(809/33), [(⟨16, by decide⟩,137), (⟨20, by decide⟩,210), (⟨3, by decide⟩,7), (⟨17, by decide⟩,154), (⟨10, by decide⟩,57), (⟨9, by decide⟩,47), (⟨11, by decide⟩,68), (⟨2, by decide⟩,4), (⟨8, by decide⟩,38), (⟨12, by decide⟩,80), (⟨7, by decide⟩,30), (⟨18, by decide⟩,172), (⟨21, by decide⟩,231), (⟨13, by decide⟩,93), (⟨6, by decide⟩,23), (⟨14, by decide⟩,107), (⟨1, by decide⟩,2), (⟨5, by decide⟩,17), (⟨19, by decide⟩,191), (⟨15, by decide⟩,122), (⟨4, by decide⟩,12)]⟩,
  ⟨(523/21), [(⟨17, by decide⟩,154), (⟨3, by decide⟩,7), (⟨10, by decide⟩,57), (⟨11, by decide⟩,68), (⟨21, by decide⟩,231), (⟨9, by decide⟩,47), (⟨18, by decide⟩,172), (⟨12, by decide⟩,80), (⟨8, by decide⟩,38), (⟨13, by decide⟩,93), (⟨2, by decide⟩,4), (⟨7, by decide⟩,30), (⟨14, by decide⟩,107), (⟨6, by decide⟩,23), (⟨19, by decide⟩,191), (⟨15, by decide⟩,122), (⟨1, by decide⟩,2), (⟨5, by decide⟩,17), (⟨16, by decide⟩,138), (⟨20, by decide⟩,211), (⟨4, by decide⟩,12)]⟩
]
private theorem ramsey22Paths6Part5_checked :
    ramseyCellCheck 29 14 (17/3) (523/21) (⟨0, by decide⟩ : Fin 22) (460/21)
      ramsey22Paths6Part5 = true := by decide +kernel

private def ramsey22Paths6Part6 : List (RamseyCell 22) := [
  ⟨(1277/51), [(⟨3, by decide⟩,7), (⟨21, by decide⟩,231), (⟨10, by decide⟩,57), (⟨11, by decide⟩,68), (⟨9, by decide⟩,47), (⟨18, by decide⟩,172), (⟨12, by decide⟩,80), (⟨8, by decide⟩,38), (⟨13, by decide⟩,93), (⟨2, by decide⟩,4), (⟨7, by decide⟩,30), (⟨14, by decide⟩,107), (⟨6, by decide⟩,23), (⟨19, by decide⟩,191), (⟨15, by decide⟩,122), (⟨5, by decide⟩,17), (⟨1, by decide⟩,2), (⟨16, by decide⟩,138), (⟨20, by decide⟩,211), (⟨4, by decide⟩,12), (⟨17, by decide⟩,155)]⟩,
  ⟨(992/39), [(⟨10, by decide⟩,57), (⟨12, by decide⟩,80), (⟨3, by decide⟩,7), (⟨9, by decide⟩,47), (⟨13, by decide⟩,93), (⟨8, by decide⟩,38), (⟨19, by decide⟩,191), (⟨14, by decide⟩,107), (⟨7, by decide⟩,30), (⟨15, by decide⟩,122), (⟨2, by decide⟩,4), (⟨6, by decide⟩,23), (⟨20, by decide⟩,211), (⟨16, by decide⟩,138), (⟨5, by decide⟩,17), (⟨1, by decide⟩,2), (⟨17, by decide⟩,155), (⟨4, by decide⟩,12), (⟨21, by decide⟩,232), (⟨18, by decide⟩,173), (⟨11, by decide⟩,69)]⟩,
  ⟨(842/33), [(⟨10, by decide⟩,57), (⟨12, by decide⟩,80), (⟨3, by decide⟩,7), (⟨9, by decide⟩,47), (⟨13, by decide⟩,93), (⟨8, by decide⟩,38), (⟨19, by decide⟩,191), (⟨14, by decide⟩,107), (⟨7, by decide⟩,30), (⟨15, by decide⟩,122), (⟨2, by decide⟩,4), (⟨6, by decide⟩,23), (⟨20, by decide⟩,211), (⟨16, by decide⟩,138), (⟨5, by decide⟩,17), (⟨1, by decide⟩,2), (⟨17, by decide⟩,155), (⟨21, by decide⟩,232), (⟨4, by decide⟩,12), (⟨18, by decide⟩,173), (⟨11, by decide⟩,69)]⟩,
  ⟨(544/21), [(⟨8, by decide⟩,38), (⟨15, by decide⟩,122), (⟨7, by decide⟩,30), (⟨20, by decide⟩,211), (⟨16, by decide⟩,138), (⟨2, by decide⟩,4), (⟨6, by decide⟩,23), (⟨17, by decide⟩,155), (⟨21, by decide⟩,232), (⟨5, by decide⟩,17), (⟨1, by decide⟩,2), (⟨18, by decide⟩,173), (⟨4, by decide⟩,12), (⟨11, by decide⟩,69), (⟨12, by decide⟩,81), (⟨10, by decide⟩,58), (⟨19, by decide⟩,192), (⟨13, by decide⟩,94), (⟨9, by decide⟩,48), (⟨14, by decide⟩,108), (⟨3, by decide⟩,8)]⟩,
  ⟨(1328/51), [(⟨15, by decide⟩,122), (⟨7, by decide⟩,30), (⟨20, by decide⟩,211), (⟨16, by decide⟩,138), (⟨6, by decide⟩,23), (⟨2, by decide⟩,4), (⟨17, by decide⟩,155), (⟨21, by decide⟩,232), (⟨5, by decide⟩,17), (⟨18, by decide⟩,173), (⟨1, by decide⟩,2), (⟨4, by decide⟩,12), (⟨11, by decide⟩,69), (⟨12, by decide⟩,81), (⟨10, by decide⟩,58), (⟨19, by decide⟩,192), (⟨13, by decide⟩,94), (⟨9, by decide⟩,48), (⟨14, by decide⟩,108), (⟨3, by decide⟩,8), (⟨8, by decide⟩,39)]⟩,
  ⟨(157/6), [(⟨16, by decide⟩,138), (⟨7, by decide⟩,30), (⟨17, by decide⟩,155), (⟨6, by decide⟩,23), (⟨21, by decide⟩,232), (⟨2, by decide⟩,4), (⟨18, by decide⟩,173), (⟨5, by decide⟩,17), (⟨1, by decide⟩,2), (⟨19, by decide⟩,192), (⟨4, by decide⟩,12), (⟨12, by decide⟩,81), (⟨11, by decide⟩,69), (⟨13, by decide⟩,94), (⟨10, by decide⟩,58), (⟨14, by decide⟩,108), (⟨9, by decide⟩,48), (⟨15, by decide⟩,123), (⟨8, by decide⟩,39), (⟨20, by decide⟩,212), (⟨3, by decide⟩,8)]⟩,
  ⟨(875/33), [(⟨17, by decide⟩,155), (⟨6, by decide⟩,23), (⟨18, by decide⟩,173), (⟨2, by decide⟩,4), (⟨5, by decide⟩,17), (⟨19, by decide⟩,192), (⟨12, by decide⟩,81), (⟨11, by decide⟩,69), (⟨13, by decide⟩,94), (⟨1, by decide⟩,2), (⟨10, by decide⟩,58), (⟨4, by decide⟩,12), (⟨14, by decide⟩,108), (⟨20, by decide⟩,212), (⟨9, by decide⟩,48), (⟨15, by decide⟩,123), (⟨8, by decide⟩,39), (⟨16, by decide⟩,139), (⟨3, by decide⟩,8), (⟨7, by decide⟩,31), (⟨21, by decide⟩,233)]⟩,
  ⟨(565/21), [(⟨18, by decide⟩,173), (⟨6, by decide⟩,23), (⟨2, by decide⟩,4), (⟨19, by decide⟩,192), (⟨5, by decide⟩,17), (⟨12, by decide⟩,81), (⟨13, by decide⟩,94), (⟨11, by decide⟩,69), (⟨14, by decide⟩,108), (⟨20, by decide⟩,212), (⟨10, by decide⟩,58), (⟨1, by decide⟩,2), (⟨4, by decide⟩,12), (⟨15, by decide⟩,123), (⟨9, by decide⟩,48), (⟨16, by decide⟩,139), (⟨8, by decide⟩,39), (⟨21, by decide⟩,233), (⟨17, by decide⟩,156), (⟨3, by decide⟩,8), (⟨7, by decide⟩,31)]⟩,
  ⟨(1379/51), [(⟨6, by decide⟩,23), (⟨19, by decide⟩,192), (⟨2, by decide⟩,4), (⟨5, by decide⟩,17), (⟨20, by decide⟩,212), (⟨12, by decide⟩,81), (⟨13, by decide⟩,94), (⟨11, by decide⟩,69), (⟨14, by decide⟩,108), (⟨10, by decide⟩,58), (⟨15, by decide⟩,123), (⟨9, by decide⟩,48), (⟨16, by decide⟩,139), (⟨4, by decide⟩,12), (⟨1, by decide⟩,2), (⟨21, by decide⟩,233), (⟨8, by decide⟩,39), (⟨17, by decide⟩,156), (⟨7, by decide⟩,31), (⟨18, by decide⟩,174), (⟨3, by decide⟩,8)]⟩,
  ⟨(163/6), [(⟨19, by decide⟩,192), (⟨6, by decide⟩,23), (⟨2, by decide⟩,4), (⟨20, by decide⟩,212), (⟨5, by decide⟩,17), (⟨13, by decide⟩,94), (⟨12, by decide⟩,81), (⟨14, by decide⟩,108), (⟨11, by decide⟩,69), (⟨15, by decide⟩,123), (⟨10, by decide⟩,58), (⟨16, by decide⟩,139), (⟨9, by decide⟩,48), (⟨21, by decide⟩,233), (⟨4, by decide⟩,12), (⟨1, by decide⟩,2), (⟨17, by decide⟩,156), (⟨8, by decide⟩,39), (⟨18, by decide⟩,174), (⟨7, by decide⟩,31), (⟨3, by decide⟩,8)]⟩,
  ⟨(908/33), [(⟨20, by decide⟩,212), (⟨13, by decide⟩,94), (⟨12, by decide⟩,81), (⟨2, by decide⟩,4), (⟨14, by decide⟩,108), (⟨5, by decide⟩,17), (⟨11, by decide⟩,69), (⟨15, by decide⟩,123), (⟨10, by decide⟩,58), (⟨21, by decide⟩,233), (⟨16, by decide⟩,139), (⟨9, by decide⟩,48), (⟨17, by decide⟩,156), (⟨4, by decide⟩,12), (⟨8, by decide⟩,39), (⟨1, by decide⟩,2), (⟨18, by decide⟩,174), (⟨7, by decide⟩,31), (⟨19, by decide⟩,193), (⟨3, by decide⟩,8), (⟨6, by decide⟩,24)]⟩,
  ⟨(586/21), [(⟨13, by decide⟩,94), (⟨14, by decide⟩,108), (⟨12, by decide⟩,81), (⟨15, by decide⟩,123), (⟨21, by decide⟩,233), (⟨11, by decide⟩,69), (⟨2, by decide⟩,4), (⟨5, by decide⟩,17), (⟨16, by decide⟩,139), (⟨10, by decide⟩,58), (⟨17, by decide⟩,156), (⟨9, by decide⟩,48), (⟨18, by decide⟩,174), (⟨4, by decide⟩,12), (⟨8, by decide⟩,39), (⟨1, by decide⟩,2), (⟨19, by decide⟩,193), (⟨7, by decide⟩,31), (⟨3, by decide⟩,8), (⟨20, by decide⟩,213), (⟨6, by decide⟩,24)]⟩
]
private theorem ramsey22Paths6Part6_checked :
    ramseyCellCheck 29 14 (17/3) (586/21) (⟨0, by decide⟩ : Fin 22) (523/21)
      ramsey22Paths6Part6 = true := by decide +kernel

private def ramsey22Paths6Part7 : List (RamseyCell 22) := [
  ⟨(1430/51), [(⟨16, by decide⟩,139), (⟨10, by decide⟩,58), (⟨17, by decide⟩,156), (⟨5, by decide⟩,17), (⟨2, by decide⟩,4), (⟨9, by decide⟩,48), (⟨18, by decide⟩,174), (⟨8, by decide⟩,39), (⟨19, by decide⟩,193), (⟨4, by decide⟩,12), (⟨1, by decide⟩,2), (⟨7, by decide⟩,31), (⟨20, by decide⟩,213), (⟨3, by decide⟩,8), (⟨6, by decide⟩,24), (⟨21, by decide⟩,234), (⟨13, by decide⟩,95), (⟨14, by decide⟩,109), (⟨12, by decide⟩,82), (⟨15, by decide⟩,124), (⟨11, by decide⟩,70)]⟩,
  ⟨(169/6), [(⟨17, by decide⟩,156), (⟨10, by decide⟩,58), (⟨5, by decide⟩,17), (⟨2, by decide⟩,4), (⟨18, by decide⟩,174), (⟨9, by decide⟩,48), (⟨19, by decide⟩,193), (⟨8, by decide⟩,39), (⟨4, by decide⟩,12), (⟨1, by decide⟩,2), (⟨20, by decide⟩,213), (⟨7, by decide⟩,31), (⟨3, by decide⟩,8), (⟨21, by decide⟩,234), (⟨6, by decide⟩,24), (⟨14, by decide⟩,109), (⟨13, by decide⟩,95), (⟨15, by decide⟩,124), (⟨12, by decide⟩,82), (⟨16, by decide⟩,140), (⟨11, by decide⟩,70)]⟩,
  ⟨(941/33), [(⟨5, by decide⟩,17), (⟨9, by decide⟩,48), (⟨2, by decide⟩,4), (⟨19, by decide⟩,193), (⟨8, by decide⟩,39), (⟨20, by decide⟩,213), (⟨4, by decide⟩,12), (⟨7, by decide⟩,31), (⟨1, by decide⟩,2), (⟨21, by decide⟩,234), (⟨14, by decide⟩,109), (⟨13, by decide⟩,95), (⟨15, by decide⟩,124), (⟨3, by decide⟩,8), (⟨12, by decide⟩,82), (⟨6, by decide⟩,24), (⟨16, by decide⟩,140), (⟨11, by decide⟩,70), (⟨17, by decide⟩,157), (⟨10, by decide⟩,59), (⟨18, by decide⟩,175)]⟩,
  ⟨(607/21), [(⟨2, by decide⟩,4), (⟨20, by decide⟩,213), (⟨8, by decide⟩,39), (⟨4, by decide⟩,12), (⟨21, by decide⟩,234), (⟨7, by decide⟩,31), (⟨1, by decide⟩,2), (⟨14, by decide⟩,109), (⟨15, by decide⟩,124), (⟨13, by decide⟩,95), (⟨16, by decide⟩,140), (⟨12, by decide⟩,82), (⟨17, by decide⟩,157), (⟨6, by decide⟩,24), (⟨3, by decide⟩,8), (⟨11, by decide⟩,70), (⟨18, by decide⟩,175), (⟨10, by decide⟩,59), (⟨19, by decide⟩,194), (⟨5, by decide⟩,18), (⟨9, by decide⟩,49)]⟩,
  ⟨29, [(⟨2, by decide⟩,4), (⟨8, by decide⟩,39), (⟨21, by decide⟩,234), (⟨4, by decide⟩,12), (⟨7, by decide⟩,31), (⟨14, by decide⟩,109), (⟨15, by decide⟩,124), (⟨13, by decide⟩,95), (⟨16, by decide⟩,140), (⟨1, by decide⟩,2), (⟨12, by decide⟩,82), (⟨17, by decide⟩,157), (⟨11, by decide⟩,70), (⟨6, by decide⟩,24), (⟨3, by decide⟩,8), (⟨18, by decide⟩,175), (⟨10, by decide⟩,59), (⟨19, by decide⟩,194), (⟨9, by decide⟩,49), (⟨5, by decide⟩,18), (⟨20, by decide⟩,214)]⟩
]
private theorem ramsey22Paths6Part7_checked :
    ramseyCellCheck 29 14 (17/3) 29 (⟨0, by decide⟩ : Fin 22) (586/21)
      ramsey22Paths6Part7 = true := by decide +kernel

private def ramsey22Join6Part0 := ramsey22Paths6Part0 ++ ramsey22Paths6Part1
private theorem ramsey22Join6Part0_checked :
    ramseyCellCheck 29 14 (17/3) (515/57) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join6Part0 = true := ramseyCellCheck_append ramsey22Paths6Part0_checked ramsey22Paths6Part1_checked

private def ramsey22Join6Part1 := ramsey22Paths6Part2 ++ ramsey22Paths6Part3
private theorem ramsey22Join6Part1_checked :
    ramseyCellCheck 29 14 (17/3) (368/21) (⟨0, by decide⟩ : Fin 22) (515/57)
      ramsey22Join6Part1 = true := ramseyCellCheck_append ramsey22Paths6Part2_checked ramsey22Paths6Part3_checked

private def ramsey22Join6Part2 := ramsey22Paths6Part4 ++ ramsey22Paths6Part5
private theorem ramsey22Join6Part2_checked :
    ramseyCellCheck 29 14 (17/3) (523/21) (⟨0, by decide⟩ : Fin 22) (368/21)
      ramsey22Join6Part2 = true := ramseyCellCheck_append ramsey22Paths6Part4_checked ramsey22Paths6Part5_checked

private def ramsey22Join6Part3 := ramsey22Paths6Part6 ++ ramsey22Paths6Part7
private theorem ramsey22Join6Part3_checked :
    ramseyCellCheck 29 14 (17/3) 29 (⟨0, by decide⟩ : Fin 22) (523/21)
      ramsey22Join6Part3 = true := ramseyCellCheck_append ramsey22Paths6Part6_checked ramsey22Paths6Part7_checked

private def ramsey22Join6Part4 := ramsey22Join6Part0 ++ ramsey22Join6Part1
private theorem ramsey22Join6Part4_checked :
    ramseyCellCheck 29 14 (17/3) (368/21) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join6Part4 = true := ramseyCellCheck_append ramsey22Join6Part0_checked ramsey22Join6Part1_checked

private def ramsey22Join6Part5 := ramsey22Join6Part2 ++ ramsey22Join6Part3
private theorem ramsey22Join6Part5_checked :
    ramseyCellCheck 29 14 (17/3) 29 (⟨0, by decide⟩ : Fin 22) (368/21)
      ramsey22Join6Part5 = true := ramseyCellCheck_append ramsey22Join6Part2_checked ramsey22Join6Part3_checked

private def ramsey22Join6Part6 := ramsey22Join6Part4 ++ ramsey22Join6Part5
private theorem ramsey22Join6Part6_checked :
    ramseyCellCheck 29 14 (17/3) 29 (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join6Part6 = true := ramseyCellCheck_append ramsey22Join6Part4_checked ramsey22Join6Part5_checked

private theorem ramsey22Row6 : ramseyMaxGap 29 22 14 = (17/3) := by
  apply le_antisymm
  · have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramsey22Join6Part6_checked
    have h := ramseyBound_of_numericCover 29 14 (17/3) 22 (by norm_num)
      (by decide) (by norm_num) hcover
    norm_num at h
    exact h
  · apply ramsey22Witness (p := 29) (q := 14) (beta := (125/6))
      (left := (13/6)) (right := (47/6)) <;> try norm_num
    intro k
    fin_cases k
    · exact ⟨0, by norm_num [ramseyLiftValue]⟩
    · exact ⟨2, by norm_num [ramseyLiftValue]⟩
    · exact ⟨4, by norm_num [ramseyLiftValue]⟩
    · exact ⟨7, by norm_num [ramseyLiftValue]⟩
    · exact ⟨11, by norm_num [ramseyLiftValue]⟩
    · exact ⟨16, by norm_num [ramseyLiftValue]⟩
    · exact ⟨22, by norm_num [ramseyLiftValue]⟩
    · exact ⟨29, by norm_num [ramseyLiftValue]⟩
    · exact ⟨37, by norm_num [ramseyLiftValue]⟩
    · exact ⟨46, by norm_num [ramseyLiftValue]⟩
    · exact ⟨56, by norm_num [ramseyLiftValue]⟩
    · exact ⟨67, by norm_num [ramseyLiftValue]⟩
    · exact ⟨79, by norm_num [ramseyLiftValue]⟩
    · exact ⟨91, by norm_num [ramseyLiftValue]⟩
    · exact ⟨105, by norm_num [ramseyLiftValue]⟩
    · exact ⟨120, by norm_num [ramseyLiftValue]⟩
    · exact ⟨136, by norm_num [ramseyLiftValue]⟩
    · exact ⟨152, by norm_num [ramseyLiftValue]⟩
    · exact ⟨170, by norm_num [ramseyLiftValue]⟩
    · exact ⟨188, by norm_num [ramseyLiftValue]⟩
    · exact ⟨208, by norm_num [ramseyLiftValue]⟩
    · exact ⟨228, by norm_num [ramseyLiftValue]⟩

private def ramsey22Paths7Part0 : List (RamseyCell 22) := [
  ⟨(13/30), [(⟨10, by decide⟩,1), (⟨21, by decide⟩,4), (⟨18, by decide⟩,3), (⟨14, by decide⟩,2), (⟨9, by decide⟩,1), (⟨8, by decide⟩,1), (⟨17, by decide⟩,3), (⟨20, by decide⟩,4), (⟨13, by decide⟩,2), (⟨7, by decide⟩,1), (⟨6, by decide⟩,1), (⟨12, by decide⟩,2), (⟨16, by decide⟩,3), (⟨5, by decide⟩,1), (⟨19, by decide⟩,4), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨11, by decide⟩,2), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨15, by decide⟩,3)]⟩,
  ⟨(14/15), [(⟨14, by decide⟩,2), (⟨9, by decide⟩,1), (⟨20, by decide⟩,4), (⟨17, by decide⟩,3), (⟨13, by decide⟩,2), (⟨8, by decide⟩,1), (⟨7, by decide⟩,1), (⟨16, by decide⟩,3), (⟨19, by decide⟩,4), (⟨12, by decide⟩,2), (⟨6, by decide⟩,1), (⟨5, by decide⟩,1), (⟨11, by decide⟩,2), (⟨15, by decide⟩,3), (⟨4, by decide⟩,1), (⟨21, by decide⟩,5), (⟨18, by decide⟩,4), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨10, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(43/30), [(⟨13, by decide⟩,2), (⟨19, by decide⟩,4), (⟨8, by decide⟩,1), (⟨16, by decide⟩,3), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨21, by decide⟩,5), (⟨15, by decide⟩,3), (⟨6, by decide⟩,1), (⟨18, by decide⟩,4), (⟨11, by decide⟩,2), (⟨5, by decide⟩,1), (⟨4, by decide⟩,1), (⟨10, by decide⟩,2), (⟨20, by decide⟩,5), (⟨14, by decide⟩,3), (⟨3, by decide⟩,1), (⟨17, by decide⟩,4), (⟨2, by decide⟩,1), (⟨9, by decide⟩,2), (⟨1, by decide⟩,1)]⟩,
  ⟨(28/15), [(⟨8, by decide⟩,1), (⟨21, by decide⟩,5), (⟨12, by decide⟩,2), (⟨7, by decide⟩,1), (⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨11, by decide⟩,2), (⟨6, by decide⟩,1), (⟨20, by decide⟩,5), (⟨5, by decide⟩,1), (⟨14, by decide⟩,3), (⟨17, by decide⟩,4), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨3, by decide⟩,1), (⟨9, by decide⟩,2), (⟨13, by decide⟩,3), (⟨2, by decide⟩,1), (⟨19, by decide⟩,5), (⟨16, by decide⟩,4), (⟨1, by decide⟩,1)]⟩,
  ⟨(83/38), [(⟨18, by decide⟩,4), (⟨15, by decide⟩,3), (⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨20, by decide⟩,5), (⟨6, by decide⟩,1), (⟨14, by decide⟩,3), (⟨17, by decide⟩,4), (⟨5, by decide⟩,1), (⟨10, by decide⟩,2), (⟨4, by decide⟩,1), (⟨19, by decide⟩,5), (⟨13, by decide⟩,3), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨16, by decide⟩,4), (⟨21, by decide⟩,6), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨8, by decide⟩,2), (⟨12, by decide⟩,3)]⟩,
  ⟨(34/13), [(⟨20, by decide⟩,5), (⟨7, by decide⟩,1), (⟨11, by decide⟩,2), (⟨17, by decide⟩,4), (⟨6, by decide⟩,1), (⟨14, by decide⟩,3), (⟨10, by decide⟩,2), (⟨5, by decide⟩,1), (⟨19, by decide⟩,5), (⟨13, by decide⟩,3), (⟨4, by decide⟩,1), (⟨16, by decide⟩,4), (⟨21, by decide⟩,6), (⟨9, by decide⟩,2), (⟨3, by decide⟩,1), (⟨2, by decide⟩,1), (⟨18, by decide⟩,5), (⟨8, by decide⟩,2), (⟨12, by decide⟩,3), (⟨15, by decide⟩,4), (⟨1, by decide⟩,1)]⟩,
  ⟨(81/26), [(⟨19, by decide⟩,5), (⟨6, by decide⟩,1), (⟨10, by decide⟩,2), (⟨21, by decide⟩,6), (⟨16, by decide⟩,4), (⟨5, by decide⟩,1), (⟨13, by decide⟩,3), (⟨9, by decide⟩,2), (⟨4, by decide⟩,1), (⟨18, by decide⟩,5), (⟨12, by decide⟩,3), (⟨3, by decide⟩,1), (⟨15, by decide⟩,4), (⟨20, by decide⟩,6), (⟨8, by decide⟩,2), (⟨2, by decide⟩,1), (⟨1, by decide⟩,1), (⟨17, by decide⟩,5), (⟨7, by decide⟩,2), (⟨11, by decide⟩,3), (⟨14, by decide⟩,4)]⟩,
  ⟨(47/13), [(⟨13, by decide⟩,3), (⟨18, by decide⟩,5), (⟨5, by decide⟩,1), (⟨20, by decide⟩,6), (⟨9, by decide⟩,2), (⟨15, by decide⟩,4), (⟨12, by decide⟩,3), (⟨4, by decide⟩,1), (⟨8, by decide⟩,2), (⟨17, by decide⟩,5), (⟨3, by decide⟩,1), (⟨11, by decide⟩,3), (⟨19, by decide⟩,6), (⟨14, by decide⟩,4), (⟨2, by decide⟩,1), (⟨21, by decide⟩,7), (⟨7, by decide⟩,2), (⟨1, by decide⟩,1), (⟨16, by decide⟩,5), (⟨10, by decide⟩,3), (⟨6, by decide⟩,2)]⟩,
  ⟨(107/26), [(⟨15, by decide⟩,4), (⟨9, by decide⟩,2), (⟨5, by decide⟩,1), (⟨12, by decide⟩,3), (⟨17, by decide⟩,5), (⟨4, by decide⟩,1), (⟨19, by decide⟩,6), (⟨8, by decide⟩,2), (⟨21, by decide⟩,7), (⟨14, by decide⟩,4), (⟨11, by decide⟩,3), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨16, by decide⟩,5), (⟨2, by decide⟩,1), (⟨10, by decide⟩,3), (⟨18, by decide⟩,6), (⟨13, by decide⟩,4), (⟨1, by decide⟩,1), (⟨20, by decide⟩,7), (⟨6, by decide⟩,2)]⟩,
  ⟨(9/2), [(⟨5, by decide⟩,1), (⟨19, by decide⟩,6), (⟨21, by decide⟩,7), (⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨4, by decide⟩,1), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨13, by decide⟩,4), (⟨10, by decide⟩,3), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨1, by decide⟩,1), (⟨15, by decide⟩,5), (⟨9, by decide⟩,3), (⟨12, by decide⟩,4), (⟨17, by decide⟩,6)]⟩,
  ⟨5, [(⟨14, by decide⟩,4), (⟨8, by decide⟩,2), (⟨11, by decide⟩,3), (⟨16, by decide⟩,5), (⟨4, by decide⟩,1), (⟨18, by decide⟩,6), (⟨20, by decide⟩,7), (⟨13, by decide⟩,4), (⟨3, by decide⟩,1), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨2, by decide⟩,1), (⟨6, by decide⟩,2), (⟨17, by decide⟩,6), (⟨21, by decide⟩,8), (⟨19, by decide⟩,7), (⟨12, by decide⟩,4), (⟨1, by decide⟩,1), (⟨9, by decide⟩,3), (⟨5, by decide⟩,2)]⟩,
  ⟨(11/2), [(⟨4, by decide⟩,1), (⟨13, by decide⟩,4), (⟨7, by decide⟩,2), (⟨10, by decide⟩,3), (⟨15, by decide⟩,5), (⟨21, by decide⟩,8), (⟨3, by decide⟩,1), (⟨17, by decide⟩,6), (⟨19, by decide⟩,7), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨9, by decide⟩,3), (⟨14, by decide⟩,5), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨16, by decide⟩,6), (⟨20, by decide⟩,8), (⟨18, by decide⟩,7), (⟨11, by decide⟩,4), (⟨8, by decide⟩,3)]⟩
]
private theorem ramsey22Paths7Part0_checked :
    ramseyCellCheck 29 (1/4) (23/4) (11/2) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Paths7Part0 = true := by decide +kernel

private def ramsey22Paths7Part1 : List (RamseyCell 22) := [
  ⟨(99/17), [(⟨13, by decide⟩,4), (⟨4, by decide⟩,1), (⟨21, by decide⟩,8), (⟨15, by decide⟩,5), (⟨10, by decide⟩,3), (⟨19, by decide⟩,7), (⟨17, by decide⟩,6), (⟨7, by decide⟩,2), (⟨3, by decide⟩,1), (⟨12, by decide⟩,4), (⟨6, by decide⟩,2), (⟨9, by decide⟩,3), (⟨2, by decide⟩,1), (⟨14, by decide⟩,5), (⟨20, by decide⟩,8), (⟨16, by decide⟩,6), (⟨18, by decide⟩,7), (⟨1, by decide⟩,1), (⟨5, by decide⟩,2), (⟨11, by decide⟩,4), (⟨8, by decide⟩,3)]⟩,
  ⟨(399/64), [(⟨4, by decide⟩,1), (⟨10, by decide⟩,3), (⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨3, by decide⟩,1), (⟨14, by decide⟩,5), (⟨20, by decide⟩,8), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨16, by decide⟩,6), (⟨18, by decide⟩,7), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5), (⟨21, by decide⟩,9), (⟨15, by decide⟩,6), (⟨19, by decide⟩,8), (⟨17, by decide⟩,7)]⟩,
  ⟨(13/2), [(⟨7, by decide⟩,2), (⟨12, by decide⟩,4), (⟨20, by decide⟩,8), (⟨3, by decide⟩,1), (⟨14, by decide⟩,5), (⟨18, by decide⟩,7), (⟨16, by decide⟩,6), (⟨9, by decide⟩,3), (⟨6, by decide⟩,2), (⟨2, by decide⟩,1), (⟨11, by decide⟩,4), (⟨21, by decide⟩,9), (⟨5, by decide⟩,2), (⟨8, by decide⟩,3), (⟨13, by decide⟩,5), (⟨19, by decide⟩,8), (⟨1, by decide⟩,1), (⟨15, by decide⟩,6), (⟨17, by decide⟩,7), (⟨10, by decide⟩,4), (⟨4, by decide⟩,2)]⟩,
  ⟨7, [(⟨14, by decide⟩,5), (⟨16, by decide⟩,6), (⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨21, by decide⟩,9), (⟨11, by decide⟩,4), (⟨19, by decide⟩,8), (⟨2, by decide⟩,1), (⟨13, by decide⟩,5), (⟨17, by decide⟩,7), (⟨15, by decide⟩,6), (⟨8, by decide⟩,3), (⟨5, by decide⟩,2), (⟨1, by decide⟩,1), (⟨10, by decide⟩,4), (⟨20, by decide⟩,9), (⟨4, by decide⟩,2), (⟨7, by decide⟩,3), (⟨12, by decide⟩,5), (⟨18, by decide⟩,8)]⟩,
  ⟨(359/48), [(⟨21, by decide⟩,9), (⟨9, by decide⟩,3), (⟨3, by decide⟩,1), (⟨19, by decide⟩,8), (⟨6, by decide⟩,2), (⟨11, by decide⟩,4), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨20, by decide⟩,9), (⟨10, by decide⟩,4), (⟨1, by decide⟩,1), (⟨18, by decide⟩,8), (⟨12, by decide⟩,5), (⟨16, by decide⟩,7), (⟨7, by decide⟩,3), (⟨14, by decide⟩,6), (⟨4, by decide⟩,2)]⟩,
  ⟨(15/2), [(⟨9, by decide⟩,3), (⟨19, by decide⟩,8), (⟨11, by decide⟩,4), (⟨3, by decide⟩,1), (⟨6, by decide⟩,2), (⟨17, by decide⟩,7), (⟨13, by decide⟩,5), (⟨15, by decide⟩,6), (⟨8, by decide⟩,3), (⟨20, by decide⟩,9), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨10, by decide⟩,4), (⟨18, by decide⟩,8), (⟨12, by decide⟩,5), (⟨16, by decide⟩,7), (⟨1, by decide⟩,1), (⟨14, by decide⟩,6), (⟨7, by decide⟩,3), (⟨21, by decide⟩,10), (⟨4, by decide⟩,2)]⟩,
  ⟨(102/13), [(⟨17, by decide⟩,7), (⟨11, by decide⟩,4), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨15, by decide⟩,6), (⟨13, by decide⟩,5), (⟨20, by decide⟩,9), (⟨8, by decide⟩,3), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨18, by decide⟩,8), (⟨10, by decide⟩,4), (⟨16, by decide⟩,7), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨1, by decide⟩,1), (⟨21, by decide⟩,10), (⟨7, by decide⟩,3), (⟨4, by decide⟩,2), (⟨19, by decide⟩,9), (⟨9, by decide⟩,4)]⟩,
  ⟨8, [(⟨6, by decide⟩,2), (⟨20, by decide⟩,9), (⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨18, by decide⟩,8), (⟨10, by decide⟩,4), (⟨2, by decide⟩,1), (⟨5, by decide⟩,2), (⟨16, by decide⟩,7), (⟨21, by decide⟩,10), (⟨12, by decide⟩,5), (⟨14, by decide⟩,6), (⟨7, by decide⟩,3), (⟨19, by decide⟩,9), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨9, by decide⟩,4), (⟨17, by decide⟩,8), (⟨11, by decide⟩,5), (⟨15, by decide⟩,7), (⟨13, by decide⟩,6)]⟩,
  ⟨(217/26), [(⟨20, by decide⟩,9), (⟨6, by decide⟩,2), (⟨3, by decide⟩,1), (⟨18, by decide⟩,8), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨21, by decide⟩,10), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨14, by decide⟩,6), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨7, by decide⟩,3), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨17, by decide⟩,8), (⟨9, by decide⟩,4), (⟨15, by decide⟩,7), (⟨11, by decide⟩,5), (⟨13, by decide⟩,6)]⟩,
  ⟨(17/2), [(⟨3, by decide⟩,1), (⟨21, by decide⟩,10), (⟨8, by decide⟩,3), (⟨16, by decide⟩,7), (⟨10, by decide⟩,4), (⟨14, by decide⟩,6), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨19, by decide⟩,9), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨17, by decide⟩,8), (⟨9, by decide⟩,4), (⟨1, by decide⟩,1), (⟨4, by decide⟩,2), (⟨15, by decide⟩,7), (⟨20, by decide⟩,10), (⟨11, by decide⟩,5), (⟨13, by decide⟩,6), (⟨6, by decide⟩,3), (⟨18, by decide⟩,9)]⟩,
  ⟨(53/6), [(⟨3, by decide⟩,1), (⟨16, by decide⟩,7), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨10, by decide⟩,4), (⟨12, by decide⟩,5), (⟨19, by decide⟩,9), (⟨5, by decide⟩,2), (⟨2, by decide⟩,1), (⟨17, by decide⟩,8), (⟨7, by decide⟩,3), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨20, by decide⟩,10), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨13, by decide⟩,6), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨6, by decide⟩,3), (⟨21, by decide⟩,11)]⟩,
  ⟨9, [(⟨3, by decide⟩,1), (⟨8, by decide⟩,3), (⟨14, by decide⟩,6), (⟨10, by decide⟩,4), (⟨19, by decide⟩,9), (⟨12, by decide⟩,5), (⟨5, by decide⟩,2), (⟨17, by decide⟩,8), (⟨2, by decide⟩,1), (⟨7, by decide⟩,3), (⟨20, by decide⟩,10), (⟨15, by decide⟩,7), (⟨9, by decide⟩,4), (⟨13, by decide⟩,6), (⟨11, by decide⟩,5), (⟨4, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,9), (⟨21, by decide⟩,11), (⟨6, by decide⟩,3), (⟨16, by decide⟩,8)]⟩
]
private theorem ramsey22Paths7Part1_checked :
    ramseyCellCheck 29 (1/4) (23/4) 9 (⟨0, by decide⟩ : Fin 22) (11/2)
      ramsey22Paths7Part1 = true := by decide +kernel

private def ramsey22Paths7Part2 : List (RamseyCell 22) := [
  ⟨(743/80), [(⟨10, by decide⟩,4), (⟨17, by decide⟩,8), (⟨5, by decide⟩,2), (⟨20, by decide⟩,10), (⟨2, by decide⟩,1), (⟨15, by decide⟩,7), (⟨7, by decide⟩,3), (⟨13, by decide⟩,6), (⟨9, by decide⟩,4), (⟨11, by decide⟩,5), (⟨18, by decide⟩,9), (⟨4, by decide⟩,2), (⟨21, by decide⟩,11), (⟨1, by decide⟩,1), (⟨16, by decide⟩,8), (⟨6, by decide⟩,3), (⟨14, by decide⟩,7), (⟨19, by decide⟩,10), (⟨8, by decide⟩,4), (⟨3, by decide⟩,2), (⟨12, by decide⟩,6)]⟩,
  ⟨(19/2), [(⟨20, by decide⟩,10), (⟨5, by decide⟩,2), (⟨15, by decide⟩,7), (⟨7, by decide⟩,3), (⟨2, by decide⟩,1), (⟨13, by decide⟩,6), (⟨18, by decide⟩,9), (⟨9, by decide⟩,4), (⟨21, by decide⟩,11), (⟨11, by decide⟩,5), (⟨4, by decide⟩,2), (⟨16, by decide⟩,8), (⟨1, by decide⟩,1), (⟨19, by decide⟩,10), (⟨6, by decide⟩,3), (⟨14, by decide⟩,7), (⟨8, by decide⟩,4), (⟨12, by decide⟩,6), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2), (⟨17, by decide⟩,9)]⟩,
  ⟨(169/17), [(⟨15, by decide⟩,7), (⟨5, by decide⟩,2), (⟨21, by decide⟩,11), (⟨13, by decide⟩,6), (⟨18, by decide⟩,9), (⟨7, by decide⟩,3), (⟨2, by decide⟩,1), (⟨11, by decide⟩,5), (⟨9, by decide⟩,4), (⟨16, by decide⟩,8), (⟨4, by decide⟩,2), (⟨19, by decide⟩,10), (⟨14, by decide⟩,7), (⟨1, by decide⟩,1), (⟨6, by decide⟩,3), (⟨12, by decide⟩,6), (⟨8, by decide⟩,4), (⟨10, by decide⟩,5), (⟨17, by decide⟩,9), (⟨20, by decide⟩,11), (⟨3, by decide⟩,2)]⟩,
  ⟨10, [(⟨21, by decide⟩,11), (⟨18, by decide⟩,9), (⟨5, by decide⟩,2), (⟨13, by decide⟩,6), (⟨7, by decide⟩,3), (⟨11, by decide⟩,5), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨4, by decide⟩,2), (⟨14, by decide⟩,7), (⟨6, by decide⟩,3), (⟨1, by decide⟩,1), (⟨12, by decide⟩,6), (⟨17, by decide⟩,9), (⟨8, by decide⟩,4), (⟨20, by decide⟩,11), (⟨10, by decide⟩,5), (⟨3, by decide⟩,2), (⟨15, by decide⟩,8)]⟩,
  ⟨(103/10), [(⟨13, by decide⟩,6), (⟨5, by decide⟩,2), (⟨11, by decide⟩,5), (⟨7, by decide⟩,3), (⟨9, by decide⟩,4), (⟨16, by decide⟩,8), (⟨2, by decide⟩,1), (⟨19, by decide⟩,10), (⟨14, by decide⟩,7), (⟨4, by decide⟩,2), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨17, by decide⟩,9), (⟨1, by decide⟩,1), (⟨20, by decide⟩,11), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨15, by decide⟩,8), (⟨3, by decide⟩,2), (⟨21, by decide⟩,12), (⟨18, by decide⟩,10)]⟩,
  ⟨(21/2), [(⟨16, by decide⟩,8), (⟨19, by decide⟩,10), (⟨7, by decide⟩,3), (⟨9, by decide⟩,4), (⟨2, by decide⟩,1), (⟨14, by decide⟩,7), (⟨20, by decide⟩,11), (⟨17, by decide⟩,9), (⟨4, by decide⟩,2), (⟨12, by decide⟩,6), (⟨6, by decide⟩,3), (⟨10, by decide⟩,5), (⟨8, by decide⟩,4), (⟨21, by decide⟩,12), (⟨1, by decide⟩,1), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨3, by decide⟩,2), (⟨13, by decide⟩,7), (⟨5, by decide⟩,3), (⟨11, by decide⟩,6)]⟩,
  ⟨(54/5), [(⟨9, by decide⟩,4), (⟨7, by decide⟩,3), (⟨14, by decide⟩,7), (⟨2, by decide⟩,1), (⟨20, by decide⟩,11), (⟨17, by decide⟩,9), (⟨12, by decide⟩,6), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨6, by decide⟩,3), (⟨8, by decide⟩,4), (⟨21, by decide⟩,12), (⟨15, by decide⟩,8), (⟨1, by decide⟩,1), (⟨18, by decide⟩,10), (⟨13, by decide⟩,7), (⟨3, by decide⟩,2), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3), (⟨16, by decide⟩,9), (⟨19, by decide⟩,11)]⟩,
  ⟨11, [(⟨14, by decide⟩,7), (⟨17, by decide⟩,9), (⟨2, by decide⟩,1), (⟨12, by decide⟩,6), (⟨21, by decide⟩,12), (⟨4, by decide⟩,2), (⟨10, by decide⟩,5), (⟨15, by decide⟩,8), (⟨18, by decide⟩,10), (⟨6, by decide⟩,3), (⟨8, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,7), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨3, by decide⟩,2), (⟨11, by decide⟩,6), (⟨5, by decide⟩,3), (⟨9, by decide⟩,5), (⟨7, by decide⟩,4), (⟨20, by decide⟩,12)]⟩,
  ⟨(639/56), [(⟨17, by decide⟩,9), (⟨21, by decide⟩,12), (⟨12, by decide⟩,6), (⟨2, by decide⟩,1), (⟨10, by decide⟩,5), (⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨4, by decide⟩,2), (⟨8, by decide⟩,4), (⟨6, by decide⟩,3), (⟨13, by decide⟩,7), (⟨1, by decide⟩,1), (⟨19, by decide⟩,11), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨3, by decide⟩,2), (⟨9, by decide⟩,5), (⟨5, by decide⟩,3), (⟨7, by decide⟩,4), (⟨20, by decide⟩,12), (⟨14, by decide⟩,8)]⟩,
  ⟨(211/18), [(⟨18, by decide⟩,10), (⟨15, by decide⟩,8), (⟨10, by decide⟩,5), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨4, by decide⟩,2), (⟨6, by decide⟩,3), (⟨19, by decide⟩,11), (⟨13, by decide⟩,7), (⟨16, by decide⟩,9), (⟨11, by decide⟩,6), (⟨1, by decide⟩,1), (⟨20, by decide⟩,12), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨14, by decide⟩,8), (⟨17, by decide⟩,10), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨21, by decide⟩,13), (⟨12, by decide⟩,7)]⟩,
  ⟨(121/10), [(⟨10, by decide⟩,5), (⟨19, by decide⟩,11), (⟨2, by decide⟩,1), (⟨8, by decide⟩,4), (⟨4, by decide⟩,2), (⟨13, by decide⟩,7), (⟨6, by decide⟩,3), (⟨16, by decide⟩,9), (⟨20, by decide⟩,12), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨1, by decide⟩,1), (⟨14, by decide⟩,8), (⟨21, by decide⟩,13), (⟨9, by decide⟩,5), (⟨3, by decide⟩,2), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨18, by decide⟩,11), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9)]⟩,
  ⟨(703/56), [(⟨16, by decide⟩,9), (⟨13, by decide⟩,7), (⟨8, by decide⟩,4), (⟨2, by decide⟩,1), (⟨20, by decide⟩,12), (⟨6, by decide⟩,3), (⟨4, by decide⟩,2), (⟨11, by decide⟩,6), (⟨17, by decide⟩,10), (⟨21, by decide⟩,13), (⟨14, by decide⟩,8), (⟨9, by decide⟩,5), (⟨1, by decide⟩,1), (⟨18, by decide⟩,11), (⟨7, by decide⟩,4), (⟨3, by decide⟩,2), (⟨5, by decide⟩,3), (⟨12, by decide⟩,7), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨10, by decide⟩,6)]⟩
]
private theorem ramsey22Paths7Part2_checked :
    ramseyCellCheck 29 (1/4) (23/4) (703/56) (⟨0, by decide⟩ : Fin 22) 9
      ramsey22Paths7Part2 = true := by decide +kernel

private def ramsey22Paths7Part3 : List (RamseyCell 22) := [
  ⟨(545/42), [(⟨6, by decide⟩,3), (⟨17, by decide⟩,10), (⟨2, by decide⟩,1), (⟨4, by decide⟩,2), (⟨11, by decide⟩,6), (⟨14, by decide⟩,8), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨1, by decide⟩,1), (⟨19, by decide⟩,12), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨10, by decide⟩,6), (⟨16, by decide⟩,10), (⟨20, by decide⟩,13), (⟨13, by decide⟩,8), (⟨8, by decide⟩,5), (⟨21, by decide⟩,14)]⟩,
  ⟨(119/9), [(⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨18, by decide⟩,11), (⟨9, by decide⟩,5), (⟨15, by decide⟩,9), (⟨19, by decide⟩,12), (⟨12, by decide⟩,7), (⟨7, by decide⟩,4), (⟨5, by decide⟩,3), (⟨20, by decide⟩,13), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨16, by decide⟩,10), (⟨10, by decide⟩,6), (⟨13, by decide⟩,8), (⟨21, by decide⟩,14), (⟨8, by decide⟩,5), (⟨17, by decide⟩,11), (⟨6, by decide⟩,4), (⟨11, by decide⟩,7), (⟨14, by decide⟩,9)]⟩,
  ⟨(247/18), [(⟨4, by decide⟩,2), (⟨2, by decide⟩,1), (⟨19, by decide⟩,12), (⟨15, by decide⟩,9), (⟨9, by decide⟩,5), (⟨12, by decide⟩,7), (⟨20, by decide⟩,13), (⟨7, by decide⟩,4), (⟨16, by decide⟩,10), (⟨5, by decide⟩,3), (⟨1, by decide⟩,1), (⟨21, by decide⟩,14), (⟨10, by decide⟩,6), (⟨3, by decide⟩,2), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨8, by decide⟩,5), (⟨14, by decide⟩,9), (⟨11, by decide⟩,7), (⟨18, by decide⟩,12), (⟨6, by decide⟩,4)]⟩,
  ⟨(113/8), [(⟨2, by decide⟩,1), (⟨12, by decide⟩,7), (⟨16, by decide⟩,10), (⟨21, by decide⟩,14), (⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨10, by decide⟩,6), (⟨17, by decide⟩,11), (⟨5, by decide⟩,3), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨19, by decide⟩,13), (⟨6, by decide⟩,4), (⟨15, by decide⟩,10), (⟨4, by decide⟩,3), (⟨20, by decide⟩,14), (⟨9, by decide⟩,6)]⟩,
  ⟨(815/56), [(⟨7, by decide⟩,4), (⟨13, by decide⟩,8), (⟨17, by decide⟩,11), (⟨10, by decide⟩,6), (⟨5, by decide⟩,3), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,5), (⟨11, by decide⟩,7), (⟨19, by decide⟩,13), (⟨15, by decide⟩,10), (⟨20, by decide⟩,14), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨21, by decide⟩,15), (⟨16, by decide⟩,11), (⟨2, by decide⟩,2)]⟩,
  ⟨(149/10), [(⟨7, by decide⟩,4), (⟨10, by decide⟩,6), (⟨18, by decide⟩,12), (⟨14, by decide⟩,9), (⟨5, by decide⟩,3), (⟨19, by decide⟩,13), (⟨11, by decide⟩,7), (⟨3, by decide⟩,2), (⟨8, by decide⟩,5), (⟨20, by decide⟩,14), (⟨15, by decide⟩,10), (⟨1, by decide⟩,1), (⟨21, by decide⟩,15), (⟨6, by decide⟩,4), (⟨12, by decide⟩,8), (⟨16, by decide⟩,11), (⟨9, by decide⟩,6), (⟨4, by decide⟩,3), (⟨17, by decide⟩,12), (⟨2, by decide⟩,2), (⟨13, by decide⟩,9)]⟩,
  ⟨(585/38), [(⟨14, by decide⟩,9), (⟨20, by decide⟩,14), (⟨5, by decide⟩,3), (⟨11, by decide⟩,7), (⟨15, by decide⟩,10), (⟨21, by decide⟩,15), (⟨8, by decide⟩,5), (⟨3, by decide⟩,2), (⟨16, by decide⟩,11), (⟨1, by decide⟩,1), (⟨12, by decide⟩,8), (⟨6, by decide⟩,4), (⟨9, by decide⟩,6), (⟨17, by decide⟩,12), (⟨13, by decide⟩,9), (⟨4, by decide⟩,3), (⟨18, by decide⟩,13), (⟨10, by decide⟩,7), (⟨2, by decide⟩,2), (⟨7, by decide⟩,5), (⟨19, by decide⟩,14)]⟩,
  ⟨(605/38), [(⟨5, by decide⟩,3), (⟨16, by decide⟩,11), (⟨8, by decide⟩,5), (⟨12, by decide⟩,8), (⟨17, by decide⟩,12), (⟨3, by decide⟩,2), (⟨9, by decide⟩,6), (⟨18, by decide⟩,13), (⟨6, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,9), (⟨19, by decide⟩,14), (⟨20, by decide⟩,15), (⟨4, by decide⟩,3), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨7, by decide⟩,5), (⟨21, by decide⟩,16), (⟨2, by decide⟩,2), (⟨15, by decide⟩,11), (⟨11, by decide⟩,8)]⟩,
  ⟨(1323/80), [(⟨12, by decide⟩,8), (⟨18, by decide⟩,13), (⟨19, by decide⟩,14), (⟨3, by decide⟩,2), (⟨13, by decide⟩,9), (⟨9, by decide⟩,6), (⟨6, by decide⟩,4), (⟨20, by decide⟩,15), (⟨21, by decide⟩,16), (⟨1, by decide⟩,1), (⟨14, by decide⟩,10), (⟨10, by decide⟩,7), (⟨4, by decide⟩,3), (⟨15, by decide⟩,11), (⟨7, by decide⟩,5), (⟨11, by decide⟩,8), (⟨16, by decide⟩,12), (⟨2, by decide⟩,2), (⟨8, by decide⟩,6), (⟨17, by decide⟩,13), (⟨5, by decide⟩,4)]⟩,
  ⟨(1363/80), [(⟨13, by decide⟩,9), (⟨21, by decide⟩,16), (⟨9, by decide⟩,6), (⟨3, by decide⟩,2), (⟨14, by decide⟩,10), (⟨6, by decide⟩,4), (⟨10, by decide⟩,7), (⟨15, by decide⟩,11), (⟨1, by decide⟩,1), (⟨7, by decide⟩,5), (⟨16, by decide⟩,12), (⟨4, by decide⟩,3), (⟨11, by decide⟩,8), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨2, by decide⟩,2), (⟨12, by decide⟩,9), (⟨8, by decide⟩,6), (⟨5, by decide⟩,4), (⟨19, by decide⟩,15), (⟨20, by decide⟩,16)]⟩,
  ⟨(663/38), [(⟨6, by decide⟩,4), (⟨15, by decide⟩,11), (⟨3, by decide⟩,2), (⟨10, by decide⟩,7), (⟨16, by decide⟩,12), (⟨17, by decide⟩,13), (⟨1, by decide⟩,1), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨4, by decide⟩,3), (⟨18, by decide⟩,14), (⟨19, by decide⟩,15), (⟨12, by decide⟩,9), (⟨20, by decide⟩,16), (⟨8, by decide⟩,6), (⟨21, by decide⟩,17), (⟨2, by decide⟩,2), (⟨13, by decide⟩,10), (⟨5, by decide⟩,4), (⟨9, by decide⟩,7), (⟨14, by decide⟩,11)]⟩,
  ⟨(575/32), [(⟨10, by decide⟩,7), (⟨6, by decide⟩,4), (⟨3, by decide⟩,2), (⟨17, by decide⟩,13), (⟨18, by decide⟩,14), (⟨11, by decide⟩,8), (⟨19, by decide⟩,15), (⟨7, by decide⟩,5), (⟨20, by decide⟩,16), (⟨21, by decide⟩,17), (⟨1, by decide⟩,1), (⟨12, by decide⟩,9), (⟨4, by decide⟩,3), (⟨8, by decide⟩,6), (⟨13, by decide⟩,10), (⟨5, by decide⟩,4), (⟨14, by decide⟩,11), (⟨2, by decide⟩,2), (⟨9, by decide⟩,7), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13)]⟩
]
private theorem ramsey22Paths7Part3_checked :
    ramseyCellCheck 29 (1/4) (23/4) (575/32) (⟨0, by decide⟩ : Fin 22) (703/56)
      ramsey22Paths7Part3 = true := by decide +kernel

private def ramsey22Paths7Part4 : List (RamseyCell 22) := [
  ⟨(591/32), [(⟨3, by decide⟩,2), (⟨11, by decide⟩,8), (⟨7, by decide⟩,5), (⟨12, by decide⟩,9), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨13, by decide⟩,10), (⟨8, by decide⟩,6), (⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨5, by decide⟩,4), (⟨9, by decide⟩,7), (⟨2, by decide⟩,2), (⟨16, by decide⟩,13), (⟨17, by decide⟩,14), (⟨10, by decide⟩,8), (⟨18, by decide⟩,15), (⟨6, by decide⟩,5), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨21, by decide⟩,18)]⟩,
  ⟨(607/32), [(⟨7, by decide⟩,5), (⟨13, by decide⟩,10), (⟨14, by decide⟩,11), (⟨8, by decide⟩,6), (⟨4, by decide⟩,3), (⟨1, by decide⟩,1), (⟨15, by decide⟩,12), (⟨16, by decide⟩,13), (⟨9, by decide⟩,7), (⟨17, by decide⟩,14), (⟨5, by decide⟩,4), (⟨18, by decide⟩,15), (⟨19, by decide⟩,16), (⟨21, by decide⟩,18), (⟨20, by decide⟩,17), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨6, by decide⟩,5), (⟨11, by decide⟩,9), (⟨3, by decide⟩,3), (⟨12, by decide⟩,10)]⟩,
  ⟨(623/32), [(⟨14, by decide⟩,11), (⟨15, by decide⟩,12), (⟨8, by decide⟩,6), (⟨16, by decide⟩,13), (⟨4, by decide⟩,3), (⟨17, by decide⟩,14), (⟨18, by decide⟩,15), (⟨21, by decide⟩,18), (⟨19, by decide⟩,16), (⟨20, by decide⟩,17), (⟨1, by decide⟩,1), (⟨9, by decide⟩,7), (⟨5, by decide⟩,4), (⟨10, by decide⟩,8), (⟨2, by decide⟩,2), (⟨11, by decide⟩,9), (⟨6, by decide⟩,5), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨3, by decide⟩,3), (⟨7, by decide⟩,6)]⟩,
  ⟨(304/15), [(⟨4, by decide⟩,3), (⟨9, by decide⟩,7), (⟨10, by decide⟩,8), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨11, by decide⟩,9), (⟨12, by decide⟩,10), (⟨6, by decide⟩,5), (⟨2, by decide⟩,2), (⟨13, by decide⟩,11), (⟨14, by decide⟩,12), (⟨15, by decide⟩,13), (⟨21, by decide⟩,19), (⟨7, by decide⟩,6), (⟨16, by decide⟩,14), (⟨20, by decide⟩,18), (⟨17, by decide⟩,15), (⟨19, by decide⟩,17), (⟨18, by decide⟩,16), (⟨3, by decide⟩,3), (⟨8, by decide⟩,7)]⟩,
  ⟨(623/30), [(⟨4, by decide⟩,3), (⟨10, by decide⟩,8), (⟨11, by decide⟩,9), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨12, by decide⟩,10), (⟨13, by decide⟩,11), (⟨21, by decide⟩,19), (⟨14, by decide⟩,12), (⟨20, by decide⟩,18), (⟨6, by decide⟩,5), (⟨15, by decide⟩,13), (⟨19, by decide⟩,17), (⟨16, by decide⟩,14), (⟨18, by decide⟩,16), (⟨17, by decide⟩,15), (⟨2, by decide⟩,2), (⟨7, by decide⟩,6), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8)]⟩,
  ⟨(319/15), [(⟨11, by decide⟩,9), (⟨21, by decide⟩,19), (⟨12, by decide⟩,10), (⟨20, by decide⟩,18), (⟨13, by decide⟩,11), (⟨19, by decide⟩,17), (⟨5, by decide⟩,4), (⟨14, by decide⟩,12), (⟨18, by decide⟩,16), (⟨15, by decide⟩,13), (⟨17, by decide⟩,15), (⟨16, by decide⟩,14), (⟨1, by decide⟩,1), (⟨6, by decide⟩,5), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨3, by decide⟩,3), (⟨9, by decide⟩,8), (⟨10, by decide⟩,9), (⟨4, by decide⟩,4)]⟩,
  ⟨(521/24), [(⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨2, by decide⟩,2), (⟨8, by decide⟩,7), (⟨9, by decide⟩,8), (⟨21, by decide⟩,20), (⟨3, by decide⟩,3), (⟨10, by decide⟩,9), (⟨20, by decide⟩,19), (⟨11, by decide⟩,10), (⟨19, by decide⟩,18), (⟨12, by decide⟩,11), (⟨18, by decide⟩,17), (⟨4, by decide⟩,4), (⟨13, by decide⟩,12), (⟨17, by decide⟩,16), (⟨14, by decide⟩,13), (⟨16, by decide⟩,15), (⟨15, by decide⟩,14)]⟩,
  ⟨(887/40), [(⟨5, by decide⟩,4), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨7, by decide⟩,6), (⟨21, by decide⟩,20), (⟨8, by decide⟩,7), (⟨2, by decide⟩,2), (⟨20, by decide⟩,19), (⟨9, by decide⟩,8), (⟨19, by decide⟩,18), (⟨10, by decide⟩,9), (⟨3, by decide⟩,3), (⟨18, by decide⟩,17), (⟨11, by decide⟩,10), (⟨17, by decide⟩,16), (⟨12, by decide⟩,11), (⟨16, by decide⟩,15), (⟨13, by decide⟩,12), (⟨15, by decide⟩,14), (⟨14, by decide⟩,13), (⟨4, by decide⟩,4)]⟩,
  ⟨(317/14), [(⟨6, by decide⟩,5), (⟨20, by decide⟩,19), (⟨7, by decide⟩,6), (⟨1, by decide⟩,1), (⟨19, by decide⟩,18), (⟨8, by decide⟩,7), (⟨18, by decide⟩,17), (⟨9, by decide⟩,8), (⟨17, by decide⟩,16), (⟨2, by decide⟩,2), (⟨10, by decide⟩,9), (⟨16, by decide⟩,15), (⟨11, by decide⟩,10), (⟨15, by decide⟩,14), (⟨12, by decide⟩,11), (⟨14, by decide⟩,13), (⟨13, by decide⟩,12), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨21, by decide⟩,21)]⟩,
  ⟨(1463/64), [(⟨7, by decide⟩,6), (⟨18, by decide⟩,17), (⟨8, by decide⟩,7), (⟨17, by decide⟩,16), (⟨1, by decide⟩,1), (⟨9, by decide⟩,8), (⟨16, by decide⟩,15), (⟨10, by decide⟩,9), (⟨15, by decide⟩,14), (⟨11, by decide⟩,10), (⟨14, by decide⟩,13), (⟨12, by decide⟩,11), (⟨13, by decide⟩,12), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨4, by decide⟩,4), (⟨21, by decide⟩,21), (⟨5, by decide⟩,5), (⟨20, by decide⟩,20), (⟨6, by decide⟩,6), (⟨19, by decide⟩,19)]⟩,
  ⟨(785/34), [(⟨7, by decide⟩,6), (⟨17, by decide⟩,16), (⟨8, by decide⟩,7), (⟨16, by decide⟩,15), (⟨9, by decide⟩,8), (⟨1, by decide⟩,1), (⟨15, by decide⟩,14), (⟨10, by decide⟩,9), (⟨14, by decide⟩,13), (⟨11, by decide⟩,10), (⟨13, by decide⟩,12), (⟨12, by decide⟩,11), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨21, by decide⟩,21), (⟨4, by decide⟩,4), (⟨20, by decide⟩,20), (⟨5, by decide⟩,5), (⟨19, by decide⟩,19), (⟨6, by decide⟩,6), (⟨18, by decide⟩,18)]⟩,
  ⟨(1679/72), [(⟨8, by decide⟩,7), (⟨15, by decide⟩,14), (⟨9, by decide⟩,8), (⟨14, by decide⟩,13), (⟨10, by decide⟩,9), (⟨13, by decide⟩,12), (⟨11, by decide⟩,10), (⟨12, by decide⟩,11), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨21, by decide⟩,21), (⟨3, by decide⟩,3), (⟨20, by decide⟩,20), (⟨4, by decide⟩,4), (⟨19, by decide⟩,19), (⟨5, by decide⟩,5), (⟨18, by decide⟩,18), (⟨6, by decide⟩,6), (⟨17, by decide⟩,17), (⟨7, by decide⟩,7), (⟨16, by decide⟩,16)]⟩
]
private theorem ramsey22Paths7Part4_checked :
    ramseyCellCheck 29 (1/4) (23/4) (1679/72) (⟨0, by decide⟩ : Fin 22) (575/32)
      ramsey22Paths7Part4 = true := by decide +kernel

private def ramsey22Paths7Part5 : List (RamseyCell 22) := [
  ⟨(895/38), [(⟨8, by decide⟩,7), (⟨14, by decide⟩,13), (⟨9, by decide⟩,8), (⟨13, by decide⟩,12), (⟨10, by decide⟩,9), (⟨12, by decide⟩,11), (⟨11, by decide⟩,10), (⟨1, by decide⟩,1), (⟨21, by decide⟩,21), (⟨2, by decide⟩,2), (⟨20, by decide⟩,20), (⟨3, by decide⟩,3), (⟨19, by decide⟩,19), (⟨4, by decide⟩,4), (⟨18, by decide⟩,18), (⟨5, by decide⟩,5), (⟨17, by decide⟩,17), (⟨6, by decide⟩,6), (⟨16, by decide⟩,16), (⟨7, by decide⟩,7), (⟨15, by decide⟩,15)]⟩,
  ⟨(1903/80), [(⟨9, by decide⟩,8), (⟨12, by decide⟩,11), (⟨10, by decide⟩,9), (⟨11, by decide⟩,10), (⟨21, by decide⟩,21), (⟨1, by decide⟩,1), (⟨20, by decide⟩,20), (⟨2, by decide⟩,2), (⟨19, by decide⟩,19), (⟨3, by decide⟩,3), (⟨18, by decide⟩,18), (⟨4, by decide⟩,4), (⟨17, by decide⟩,17), (⟨5, by decide⟩,5), (⟨16, by decide⟩,16), (⟨6, by decide⟩,6), (⟨15, by decide⟩,15), (⟨7, by decide⟩,7), (⟨14, by decide⟩,14), (⟨8, by decide⟩,8), (⟨13, by decide⟩,13)]⟩,
  ⟨(457/19), [(⟨20, by decide⟩,20), (⟨1, by decide⟩,1), (⟨19, by decide⟩,19), (⟨2, by decide⟩,2), (⟨18, by decide⟩,18), (⟨3, by decide⟩,3), (⟨17, by decide⟩,17), (⟨4, by decide⟩,4), (⟨16, by decide⟩,16), (⟨5, by decide⟩,5), (⟨15, by decide⟩,15), (⟨6, by decide⟩,6), (⟨14, by decide⟩,14), (⟨7, by decide⟩,7), (⟨13, by decide⟩,13), (⟨8, by decide⟩,8), (⟨12, by decide⟩,12), (⟨9, by decide⟩,9), (⟨11, by decide⟩,11), (⟨21, by decide⟩,22), (⟨10, by decide⟩,10)]⟩,
  ⟨(1943/80), [(⟨19, by decide⟩,19), (⟨1, by decide⟩,1), (⟨18, by decide⟩,18), (⟨2, by decide⟩,2), (⟨17, by decide⟩,17), (⟨3, by decide⟩,3), (⟨16, by decide⟩,16), (⟨4, by decide⟩,4), (⟨15, by decide⟩,15), (⟨5, by decide⟩,5), (⟨14, by decide⟩,14), (⟨6, by decide⟩,6), (⟨13, by decide⟩,13), (⟨7, by decide⟩,7), (⟨21, by decide⟩,22), (⟨12, by decide⟩,12), (⟨8, by decide⟩,8), (⟨11, by decide⟩,11), (⟨9, by decide⟩,9), (⟨10, by decide⟩,10), (⟨20, by decide⟩,21)]⟩,
  ⟨(933/38), [(⟨18, by decide⟩,18), (⟨1, by decide⟩,1), (⟨17, by decide⟩,17), (⟨2, by decide⟩,2), (⟨16, by decide⟩,16), (⟨3, by decide⟩,3), (⟨15, by decide⟩,15), (⟨4, by decide⟩,4), (⟨14, by decide⟩,14), (⟨5, by decide⟩,5), (⟨21, by decide⟩,22), (⟨13, by decide⟩,13), (⟨6, by decide⟩,6), (⟨12, by decide⟩,12), (⟨7, by decide⟩,7), (⟨11, by decide⟩,11), (⟨8, by decide⟩,8), (⟨10, by decide⟩,10), (⟨9, by decide⟩,9), (⟨20, by decide⟩,21), (⟨19, by decide⟩,20)]⟩,
  ⟨(1787/72), [(⟨17, by decide⟩,17), (⟨1, by decide⟩,1), (⟨16, by decide⟩,16), (⟨2, by decide⟩,2), (⟨15, by decide⟩,15), (⟨3, by decide⟩,3), (⟨21, by decide⟩,22), (⟨14, by decide⟩,14), (⟨4, by decide⟩,4), (⟨13, by decide⟩,13), (⟨5, by decide⟩,5), (⟨12, by decide⟩,12), (⟨6, by decide⟩,6), (⟨20, by decide⟩,21), (⟨11, by decide⟩,11), (⟨7, by decide⟩,7), (⟨10, by decide⟩,10), (⟨8, by decide⟩,8), (⟨9, by decide⟩,9), (⟨19, by decide⟩,20), (⟨18, by decide⟩,19)]⟩,
  ⟨(853/34), [(⟨16, by decide⟩,16), (⟨1, by decide⟩,1), (⟨15, by decide⟩,15), (⟨2, by decide⟩,2), (⟨21, by decide⟩,22), (⟨14, by decide⟩,14), (⟨3, by decide⟩,3), (⟨13, by decide⟩,13), (⟨4, by decide⟩,4), (⟨20, by decide⟩,21), (⟨12, by decide⟩,12), (⟨5, by decide⟩,5), (⟨11, by decide⟩,11), (⟨6, by decide⟩,6), (⟨10, by decide⟩,10), (⟨7, by decide⟩,7), (⟨9, by decide⟩,9), (⟨8, by decide⟩,8), (⟨19, by decide⟩,20), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18)]⟩,
  ⟨(1067/42), [(⟨15, by decide⟩,15), (⟨1, by decide⟩,1), (⟨14, by decide⟩,14), (⟨20, by decide⟩,21), (⟨2, by decide⟩,2), (⟨13, by decide⟩,13), (⟨3, by decide⟩,3), (⟨12, by decide⟩,12), (⟨4, by decide⟩,4), (⟨19, by decide⟩,20), (⟨11, by decide⟩,11), (⟨5, by decide⟩,5), (⟨10, by decide⟩,10), (⟨6, by decide⟩,6), (⟨9, by decide⟩,9), (⟨7, by decide⟩,7), (⟨8, by decide⟩,8), (⟨18, by decide⟩,19), (⟨17, by decide⟩,18), (⟨16, by decide⟩,17), (⟨21, by decide⟩,23)]⟩,
  ⟨(1451/56), [(⟨13, by decide⟩,13), (⟨1, by decide⟩,1), (⟨19, by decide⟩,20), (⟨12, by decide⟩,12), (⟨2, by decide⟩,2), (⟨11, by decide⟩,11), (⟨3, by decide⟩,3), (⟨10, by decide⟩,10), (⟨4, by decide⟩,4), (⟨18, by decide⟩,19), (⟨9, by decide⟩,9), (⟨5, by decide⟩,5), (⟨8, by decide⟩,8), (⟨6, by decide⟩,6), (⟨7, by decide⟩,7), (⟨17, by decide⟩,18), (⟨21, by decide⟩,23), (⟨16, by decide⟩,17), (⟨15, by decide⟩,16), (⟨20, by decide⟩,22), (⟨14, by decide⟩,15)]⟩,
  ⟨(1271/48), [(⟨18, by decide⟩,19), (⟨11, by decide⟩,11), (⟨1, by decide⟩,1), (⟨10, by decide⟩,10), (⟨2, by decide⟩,2), (⟨9, by decide⟩,9), (⟨3, by decide⟩,3), (⟨17, by decide⟩,18), (⟨8, by decide⟩,8), (⟨4, by decide⟩,4), (⟨7, by decide⟩,7), (⟨5, by decide⟩,5), (⟨6, by decide⟩,6), (⟨21, by decide⟩,23), (⟨16, by decide⟩,17), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨14, by decide⟩,15), (⟨19, by decide⟩,21), (⟨13, by decide⟩,14), (⟨12, by decide⟩,13)]⟩,
  ⟨(595/22), [(⟨9, by decide⟩,9), (⟨1, by decide⟩,1), (⟨8, by decide⟩,8), (⟨2, by decide⟩,2), (⟨16, by decide⟩,17), (⟨7, by decide⟩,7), (⟨3, by decide⟩,3), (⟨6, by decide⟩,6), (⟨4, by decide⟩,4), (⟨5, by decide⟩,5), (⟨20, by decide⟩,22), (⟨15, by decide⟩,16), (⟨19, by decide⟩,21), (⟨14, by decide⟩,15), (⟨13, by decide⟩,14), (⟨18, by decide⟩,20), (⟨12, by decide⟩,13), (⟨11, by decide⟩,12), (⟨17, by decide⟩,19), (⟨21, by decide⟩,24), (⟨10, by decide⟩,11)]⟩,
  ⟨(719/26), [(⟨19, by decide⟩,21), (⟨6, by decide⟩,6), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨3, by decide⟩,3), (⟨14, by decide⟩,15), (⟨18, by decide⟩,20), (⟨13, by decide⟩,14), (⟨21, by decide⟩,24), (⟨12, by decide⟩,13), (⟨17, by decide⟩,19), (⟨11, by decide⟩,12), (⟨10, by decide⟩,11), (⟨20, by decide⟩,23), (⟨16, by decide⟩,18), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨15, by decide⟩,17), (⟨7, by decide⟩,8)]⟩
]
private theorem ramsey22Paths7Part5_checked :
    ramseyCellCheck 29 (1/4) (23/4) (719/26) (⟨0, by decide⟩ : Fin 22) (1679/72)
      ramsey22Paths7Part5 = true := by decide +kernel

private def ramsey22Paths7Part6 : List (RamseyCell 22) := [
  ⟨(959/34), [(⟨21, by decide⟩,24), (⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨13, by decide⟩,14), (⟨17, by decide⟩,19), (⟨12, by decide⟩,13), (⟨20, by decide⟩,23), (⟨11, by decide⟩,12), (⟨16, by decide⟩,18), (⟨10, by decide⟩,11), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨14, by decide⟩,16), (⟨18, by decide⟩,21), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6)]⟩,
  ⟨(229/8), [(⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨20, by decide⟩,23), (⟨12, by decide⟩,13), (⟨16, by decide⟩,18), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨10, by decide⟩,11), (⟨15, by decide⟩,17), (⟨9, by decide⟩,10), (⟨8, by decide⟩,9), (⟨18, by decide⟩,21), (⟨14, by decide⟩,16), (⟨21, by decide⟩,25), (⟨7, by decide⟩,8), (⟨6, by decide⟩,7), (⟨13, by decide⟩,15), (⟨5, by decide⟩,6), (⟨17, by decide⟩,20), (⟨4, by decide⟩,5), (⟨3, by decide⟩,4)]⟩,
  ⟨29, [(⟨1, by decide⟩,1), (⟨11, by decide⟩,12), (⟨19, by decide⟩,22), (⟨15, by decide⟩,17), (⟨10, by decide⟩,11), (⟨18, by decide⟩,21), (⟨9, by decide⟩,10), (⟨21, by decide⟩,25), (⟨14, by decide⟩,16), (⟨8, by decide⟩,9), (⟨7, by decide⟩,8), (⟨13, by decide⟩,15), (⟨17, by decide⟩,20), (⟨20, by decide⟩,24), (⟨6, by decide⟩,7), (⟨5, by decide⟩,6), (⟨12, by decide⟩,14), (⟨4, by decide⟩,5), (⟨16, by decide⟩,19), (⟨3, by decide⟩,4), (⟨2, by decide⟩,3)]⟩
]
private theorem ramsey22Paths7Part6_checked :
    ramseyCellCheck 29 (1/4) (23/4) 29 (⟨0, by decide⟩ : Fin 22) (719/26)
      ramsey22Paths7Part6 = true := by decide +kernel

private def ramsey22Join7Part0 := ramsey22Paths7Part0 ++ ramsey22Paths7Part1
private theorem ramsey22Join7Part0_checked :
    ramseyCellCheck 29 (1/4) (23/4) 9 (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join7Part0 = true := ramseyCellCheck_append ramsey22Paths7Part0_checked ramsey22Paths7Part1_checked

private def ramsey22Join7Part1 := ramsey22Paths7Part2 ++ ramsey22Paths7Part3
private theorem ramsey22Join7Part1_checked :
    ramseyCellCheck 29 (1/4) (23/4) (575/32) (⟨0, by decide⟩ : Fin 22) 9
      ramsey22Join7Part1 = true := ramseyCellCheck_append ramsey22Paths7Part2_checked ramsey22Paths7Part3_checked

private def ramsey22Join7Part2 := ramsey22Paths7Part4 ++ ramsey22Paths7Part5
private theorem ramsey22Join7Part2_checked :
    ramseyCellCheck 29 (1/4) (23/4) (719/26) (⟨0, by decide⟩ : Fin 22) (575/32)
      ramsey22Join7Part2 = true := ramseyCellCheck_append ramsey22Paths7Part4_checked ramsey22Paths7Part5_checked

private def ramsey22Join7Part3 := ramsey22Join7Part0 ++ ramsey22Join7Part1
private theorem ramsey22Join7Part3_checked :
    ramseyCellCheck 29 (1/4) (23/4) (575/32) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join7Part3 = true := ramseyCellCheck_append ramsey22Join7Part0_checked ramsey22Join7Part1_checked

private def ramsey22Join7Part4 := ramsey22Join7Part2 ++ ramsey22Paths7Part6
private theorem ramsey22Join7Part4_checked :
    ramseyCellCheck 29 (1/4) (23/4) 29 (⟨0, by decide⟩ : Fin 22) (575/32)
      ramsey22Join7Part4 = true := ramseyCellCheck_append ramsey22Join7Part2_checked ramsey22Paths7Part6_checked

private def ramsey22Join7Part5 := ramsey22Join7Part3 ++ ramsey22Join7Part4
private theorem ramsey22Join7Part5_checked :
    ramseyCellCheck 29 (1/4) (23/4) 29 (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join7Part5 = true := ramseyCellCheck_append ramsey22Join7Part3_checked ramsey22Join7Part4_checked

private theorem ramsey22Row7 : ramseyMaxGap 29 22 (1/4) = (23/4) := by
  apply le_antisymm
  · have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramsey22Join7Part5_checked
    have h := ramseyBound_of_numericCover 29 (1/4) (23/4) 22 (by norm_num)
      (by decide) (by norm_num) hcover
    norm_num at h
    exact h
  · apply ramsey22Witness (p := 29) (q := (1/4)) (beta := 11)
      (left := 12) (right := (71/4)) <;> try norm_num
    intro k
    fin_cases k
    · exact ⟨0, by norm_num [ramseyLiftValue]⟩
    · exact ⟨1, by norm_num [ramseyLiftValue]⟩
    · exact ⟨1, by norm_num [ramseyLiftValue]⟩
    · exact ⟨2, by norm_num [ramseyLiftValue]⟩
    · exact ⟨2, by norm_num [ramseyLiftValue]⟩
    · exact ⟨3, by norm_num [ramseyLiftValue]⟩
    · exact ⟨3, by norm_num [ramseyLiftValue]⟩
    · exact ⟨4, by norm_num [ramseyLiftValue]⟩
    · exact ⟨4, by norm_num [ramseyLiftValue]⟩
    · exact ⟨5, by norm_num [ramseyLiftValue]⟩
    · exact ⟨5, by norm_num [ramseyLiftValue]⟩
    · exact ⟨6, by norm_num [ramseyLiftValue]⟩
    · exact ⟨6, by norm_num [ramseyLiftValue]⟩
    · exact ⟨7, by norm_num [ramseyLiftValue]⟩
    · exact ⟨7, by norm_num [ramseyLiftValue]⟩
    · exact ⟨8, by norm_num [ramseyLiftValue]⟩
    · exact ⟨9, by norm_num [ramseyLiftValue]⟩
    · exact ⟨9, by norm_num [ramseyLiftValue]⟩
    · exact ⟨10, by norm_num [ramseyLiftValue]⟩
    · exact ⟨11, by norm_num [ramseyLiftValue]⟩
    · exact ⟨12, by norm_num [ramseyLiftValue]⟩
    · exact ⟨12, by norm_num [ramseyLiftValue]⟩

private def ramsey22Paths8Part0 : List (RamseyCell 22) := [
  ⟨(755/2112), [(⟨2, by decide⟩,2), (⟨20, by decide⟩,197), (⟨12, by decide⟩,71), (⟨9, by decide⟩,40), (⟨4, by decide⟩,8), (⟨15, by decide⟩,111), (⟨19, by decide⟩,178), (⟨6, by decide⟩,18), (⟨11, by decide⟩,60), (⟨8, by decide⟩,32), (⟨18, by decide⟩,160), (⟨14, by decide⟩,97), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨5, by decide⟩,13), (⟨17, by decide⟩,143), (⟨10, by decide⟩,50), (⟨13, by decide⟩,84), (⟨7, by decide⟩,25), (⟨21, by decide⟩,218), (⟨16, by decide⟩,127)]⟩,
  ⟨(1715/2112), [(⟨4, by decide⟩,8), (⟨6, by decide⟩,18), (⟨18, by decide⟩,160), (⟨11, by decide⟩,60), (⟨14, by decide⟩,97), (⟨8, by decide⟩,32), (⟨17, by decide⟩,143), (⟨1, by decide⟩,1), (⟨3, by decide⟩,5), (⟨21, by decide⟩,218), (⟨13, by decide⟩,84), (⟨10, by decide⟩,50), (⟨5, by decide⟩,13), (⟨16, by decide⟩,127), (⟨20, by decide⟩,198), (⟨7, by decide⟩,25), (⟨12, by decide⟩,72), (⟨9, by decide⟩,41), (⟨19, by decide⟩,179), (⟨15, by decide⟩,112), (⟨2, by decide⟩,3)]⟩,
  ⟨(2675/2112), [(⟨14, by decide⟩,97), (⟨11, by decide⟩,60), (⟨6, by decide⟩,18), (⟨17, by decide⟩,143), (⟨21, by decide⟩,218), (⟨8, by decide⟩,32), (⟨13, by decide⟩,84), (⟨10, by decide⟩,50), (⟨20, by decide⟩,198), (⟨16, by decide⟩,127), (⟨3, by decide⟩,5), (⟨1, by decide⟩,1), (⟨5, by decide⟩,13), (⟨7, by decide⟩,25), (⟨19, by decide⟩,179), (⟨12, by decide⟩,72), (⟨15, by decide⟩,112), (⟨9, by decide⟩,41), (⟨18, by decide⟩,161), (⟨2, by decide⟩,3), (⟨4, by decide⟩,9)]⟩,
  ⟨(3635/2112), [(⟨8, by decide⟩,32), (⟨20, by decide⟩,198), (⟨13, by decide⟩,84), (⟨16, by decide⟩,127), (⟨10, by decide⟩,50), (⟨19, by decide⟩,179), (⟨3, by decide⟩,5), (⟨5, by decide⟩,13), (⟨1, by decide⟩,1), (⟨15, by decide⟩,112), (⟨7, by decide⟩,25), (⟨12, by decide⟩,72), (⟨18, by decide⟩,161), (⟨9, by decide⟩,41), (⟨14, by decide⟩,98), (⟨11, by decide⟩,61), (⟨4, by decide⟩,9), (⟨2, by decide⟩,3), (⟨21, by decide⟩,219), (⟨17, by decide⟩,144), (⟨6, by decide⟩,19)]⟩,
  ⟨(4595/2112), [(⟨13, by decide⟩,84), (⟨19, by decide⟩,179), (⟨10, by decide⟩,50), (⟨15, by decide⟩,112), (⟨12, by decide⟩,72), (⟨5, by decide⟩,13), (⟨3, by decide⟩,5), (⟨18, by decide⟩,161), (⟨7, by decide⟩,25), (⟨1, by decide⟩,1), (⟨9, by decide⟩,41), (⟨21, by decide⟩,219), (⟨14, by decide⟩,98), (⟨17, by decide⟩,144), (⟨11, by decide⟩,61), (⟨20, by decide⟩,199), (⟨4, by decide⟩,9), (⟨6, by decide⟩,19), (⟨2, by decide⟩,3), (⟨16, by decide⟩,128), (⟨8, by decide⟩,33)]⟩,
  ⟨(505/192), [(⟨15, by decide⟩,112), (⟨18, by decide⟩,161), (⟨12, by decide⟩,72), (⟨21, by decide⟩,219), (⟨5, by decide⟩,13), (⟨7, by decide⟩,25), (⟨3, by decide⟩,5), (⟨17, by decide⟩,144), (⟨9, by decide⟩,41), (⟨1, by decide⟩,1), (⟨14, by decide⟩,98), (⟨20, by decide⟩,199), (⟨11, by decide⟩,61), (⟨16, by decide⟩,128), (⟨13, by decide⟩,85), (⟨6, by decide⟩,19), (⟨4, by decide⟩,9), (⟨19, by decide⟩,180), (⟨8, by decide⟩,33), (⟨2, by decide⟩,3), (⟨10, by decide⟩,51)]⟩,
  ⟨(3131/1056), [(⟨12, by decide⟩,72), (⟨17, by decide⟩,144), (⟨5, by decide⟩,13), (⟨14, by decide⟩,98), (⟨7, by decide⟩,25), (⟨20, by decide⟩,199), (⟨3, by decide⟩,5), (⟨9, by decide⟩,41), (⟨1, by decide⟩,1), (⟨11, by decide⟩,61), (⟨16, by decide⟩,128), (⟨19, by decide⟩,180), (⟨13, by decide⟩,85), (⟨6, by decide⟩,19), (⟨4, by decide⟩,9), (⟨8, by decide⟩,33), (⟨2, by decide⟩,3), (⟨10, by decide⟩,51), (⟨18, by decide⟩,162), (⟨15, by decide⟩,113), (⟨21, by decide⟩,220)]⟩,
  ⟨(401/132), [(⟨17, by decide⟩,144), (⟨14, by decide⟩,98), (⟨7, by decide⟩,25), (⟨5, by decide⟩,13), (⟨20, by decide⟩,199), (⟨9, by decide⟩,41), (⟨3, by decide⟩,5), (⟨11, by decide⟩,61), (⟨1, by decide⟩,1), (⟨16, by decide⟩,128), (⟨19, by decide⟩,180), (⟨13, by decide⟩,85), (⟨6, by decide⟩,19), (⟨8, by decide⟩,33), (⟨4, by decide⟩,9), (⟨10, by decide⟩,51), (⟨2, by decide⟩,3), (⟨18, by decide⟩,162), (⟨15, by decide⟩,113), (⟨21, by decide⟩,220), (⟨12, by decide⟩,73)]⟩,
  ⟨(6467/1980), [(⟨14, by decide⟩,98), (⟨7, by decide⟩,25), (⟨5, by decide⟩,13), (⟨9, by decide⟩,41), (⟨3, by decide⟩,5), (⟨11, by decide⟩,61), (⟨19, by decide⟩,180), (⟨16, by decide⟩,128), (⟨1, by decide⟩,1), (⟨13, by decide⟩,85), (⟨18, by decide⟩,162), (⟨6, by decide⟩,19), (⟨8, by decide⟩,33), (⟨15, by decide⟩,113), (⟨4, by decide⟩,9), (⟨21, by decide⟩,220), (⟨10, by decide⟩,51), (⟨2, by decide⟩,3), (⟨12, by decide⟩,73), (⟨17, by decide⟩,145), (⟨20, by decide⟩,200)]⟩,
  ⟨(601/168), [(⟨7, by decide⟩,25), (⟨9, by decide⟩,41), (⟨5, by decide⟩,13), (⟨11, by decide⟩,61), (⟨3, by decide⟩,5), (⟨19, by decide⟩,180), (⟨16, by decide⟩,128), (⟨13, by decide⟩,85), (⟨1, by decide⟩,1), (⟨18, by decide⟩,162), (⟨15, by decide⟩,113), (⟨8, by decide⟩,33), (⟨6, by decide⟩,19), (⟨21, by decide⟩,220), (⟨10, by decide⟩,51), (⟨4, by decide⟩,9), (⟨12, by decide⟩,73), (⟨2, by decide⟩,3), (⟨17, by decide⟩,145), (⟨20, by decide⟩,200), (⟨14, by decide⟩,99)]⟩,
  ⟨(7367/1980), [(⟨7, by decide⟩,25), (⟨9, by decide⟩,41), (⟨16, by decide⟩,128), (⟨5, by decide⟩,13), (⟨11, by decide⟩,61), (⟨3, by decide⟩,5), (⟨13, by decide⟩,85), (⟨18, by decide⟩,162), (⟨21, by decide⟩,220), (⟨1, by decide⟩,1), (⟨15, by decide⟩,113), (⟨8, by decide⟩,33), (⟨6, by decide⟩,19), (⟨10, by decide⟩,51), (⟨4, by decide⟩,9), (⟨12, by decide⟩,73), (⟨20, by decide⟩,200), (⟨17, by decide⟩,145), (⟨2, by decide⟩,3), (⟨14, by decide⟩,99), (⟨19, by decide⟩,181)]⟩,
  ⟨(7451/1848), [(⟨5, by decide⟩,13), (⟨13, by decide⟩,85), (⟨18, by decide⟩,162), (⟨3, by decide⟩,5), (⟨21, by decide⟩,220), (⟨15, by decide⟩,113), (⟨1, by decide⟩,1), (⟨8, by decide⟩,33), (⟨10, by decide⟩,51), (⟨6, by decide⟩,19), (⟨20, by decide⟩,200), (⟨17, by decide⟩,145), (⟨12, by decide⟩,73), (⟨4, by decide⟩,9), (⟨14, by decide⟩,99), (⟨2, by decide⟩,3), (⟨19, by decide⟩,181), (⟨16, by decide⟩,129), (⟨9, by decide⟩,42), (⟨7, by decide⟩,26), (⟨11, by decide⟩,62)]⟩
]
private theorem ramsey22Paths8Part0_checked :
    ramseyCellCheck 29 (157/11) (731/132) (7451/1848) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Paths8Part0 = true := by decide +kernel

private def ramsey22Paths8Part1 : List (RamseyCell 22) := [
  ⟨(8267/1980), [(⟨5, by decide⟩,13), (⟨13, by decide⟩,85), (⟨21, by decide⟩,220), (⟨18, by decide⟩,162), (⟨3, by decide⟩,5), (⟨15, by decide⟩,113), (⟨20, by decide⟩,200), (⟨1, by decide⟩,1), (⟨8, by decide⟩,33), (⟨10, by decide⟩,51), (⟨17, by decide⟩,145), (⟨6, by decide⟩,19), (⟨12, by decide⟩,73), (⟨4, by decide⟩,9), (⟨14, by decide⟩,99), (⟨19, by decide⟩,181), (⟨2, by decide⟩,3), (⟨16, by decide⟩,129), (⟨9, by decide⟩,42), (⟨7, by decide⟩,26), (⟨11, by decide⟩,62)]⟩,
  ⟨(8291/1848), [(⟨15, by decide⟩,113), (⟨3, by decide⟩,5), (⟨20, by decide⟩,200), (⟨17, by decide⟩,145), (⟨10, by decide⟩,51), (⟨1, by decide⟩,1), (⟨8, by decide⟩,33), (⟨12, by decide⟩,73), (⟨6, by decide⟩,19), (⟨14, by decide⟩,99), (⟨4, by decide⟩,9), (⟨19, by decide⟩,181), (⟨16, by decide⟩,129), (⟨2, by decide⟩,3), (⟨9, by decide⟩,42), (⟨11, by decide⟩,62), (⟨7, by decide⟩,26), (⟨21, by decide⟩,221), (⟨13, by decide⟩,86), (⟨18, by decide⟩,163), (⟨5, by decide⟩,14)]⟩,
  ⟨(9167/1980), [(⟨20, by decide⟩,200), (⟨3, by decide⟩,5), (⟨17, by decide⟩,145), (⟨10, by decide⟩,51), (⟨8, by decide⟩,33), (⟨12, by decide⟩,73), (⟨1, by decide⟩,1), (⟨6, by decide⟩,19), (⟨14, by decide⟩,99), (⟨19, by decide⟩,181), (⟨4, by decide⟩,9), (⟨16, by decide⟩,129), (⟨21, by decide⟩,221), (⟨2, by decide⟩,3), (⟨9, by decide⟩,42), (⟨11, by decide⟩,62), (⟨18, by decide⟩,163), (⟨7, by decide⟩,26), (⟨13, by decide⟩,86), (⟨5, by decide⟩,14), (⟨15, by decide⟩,114)]⟩,
  ⟨(11315/2244), [(⟨3, by decide⟩,5), (⟨10, by decide⟩,51), (⟨12, by decide⟩,73), (⟨19, by decide⟩,181), (⟨8, by decide⟩,33), (⟨14, by decide⟩,99), (⟨6, by decide⟩,19), (⟨1, by decide⟩,1), (⟨16, by decide⟩,129), (⟨21, by decide⟩,221), (⟨4, by decide⟩,9), (⟨18, by decide⟩,163), (⟨11, by decide⟩,62), (⟨9, by decide⟩,42), (⟨13, by decide⟩,86), (⟨2, by decide⟩,3), (⟨7, by decide⟩,26), (⟨15, by decide⟩,114), (⟨20, by decide⟩,201), (⟨5, by decide⟩,14), (⟨17, by decide⟩,146)]⟩,
  ⟨(679/132), [(⟨19, by decide⟩,181), (⟨3, by decide⟩,5), (⟨12, by decide⟩,73), (⟨10, by decide⟩,51), (⟨14, by decide⟩,99), (⟨8, by decide⟩,33), (⟨16, by decide⟩,129), (⟨6, by decide⟩,19), (⟨21, by decide⟩,221), (⟨1, by decide⟩,1), (⟨18, by decide⟩,163), (⟨4, by decide⟩,9), (⟨11, by decide⟩,62), (⟨13, by decide⟩,86), (⟨9, by decide⟩,42), (⟨15, by decide⟩,114), (⟨7, by decide⟩,26), (⟨20, by decide⟩,201), (⟨2, by decide⟩,3), (⟨17, by decide⟩,146), (⟨5, by decide⟩,14)]⟩,
  ⟨(12335/2244), [(⟨3, by decide⟩,5), (⟨8, by decide⟩,33), (⟨16, by decide⟩,129), (⟨21, by decide⟩,221), (⟨6, by decide⟩,19), (⟨18, by decide⟩,163), (⟨1, by decide⟩,1), (⟨4, by decide⟩,9), (⟨11, by decide⟩,62), (⟨13, by decide⟩,86), (⟨20, by decide⟩,201), (⟨9, by decide⟩,42), (⟨15, by decide⟩,114), (⟨7, by decide⟩,26), (⟨17, by decide⟩,146), (⟨2, by decide⟩,3), (⟨5, by decide⟩,14), (⟨19, by decide⟩,182), (⟨12, by decide⟩,74), (⟨10, by decide⟩,52), (⟨14, by decide⟩,100)]⟩,
  ⟨(739/132), [(⟨3, by decide⟩,5), (⟨18, by decide⟩,163), (⟨6, by decide⟩,19), (⟨1, by decide⟩,1), (⟨20, by decide⟩,201), (⟨4, by decide⟩,9), (⟨13, by decide⟩,86), (⟨11, by decide⟩,62), (⟨15, by decide⟩,114), (⟨9, by decide⟩,42), (⟨17, by decide⟩,146), (⟨7, by decide⟩,26), (⟨2, by decide⟩,3), (⟨19, by decide⟩,182), (⟨5, by decide⟩,14), (⟨12, by decide⟩,74), (⟨14, by decide⟩,100), (⟨10, by decide⟩,52), (⟨16, by decide⟩,130), (⟨8, by decide⟩,34), (⟨21, by decide⟩,222)]⟩,
  ⟨(13355/2244), [(⟨6, by decide⟩,19), (⟨20, by decide⟩,201), (⟨13, by decide⟩,86), (⟨11, by decide⟩,62), (⟨1, by decide⟩,1), (⟨15, by decide⟩,114), (⟨4, by decide⟩,9), (⟨9, by decide⟩,42), (⟨17, by decide⟩,146), (⟨7, by decide⟩,26), (⟨19, by decide⟩,182), (⟨2, by decide⟩,3), (⟨5, by decide⟩,14), (⟨12, by decide⟩,74), (⟨14, by decide⟩,100), (⟨10, by decide⟩,52), (⟨21, by decide⟩,222), (⟨16, by decide⟩,130), (⟨8, by decide⟩,34), (⟨3, by decide⟩,6), (⟨18, by decide⟩,164)]⟩,
  ⟨(799/132), [(⟨20, by decide⟩,201), (⟨6, by decide⟩,19), (⟨13, by decide⟩,86), (⟨15, by decide⟩,114), (⟨11, by decide⟩,62), (⟨17, by decide⟩,146), (⟨9, by decide⟩,42), (⟨1, by decide⟩,1), (⟨4, by decide⟩,9), (⟨19, by decide⟩,182), (⟨7, by decide⟩,26), (⟨2, by decide⟩,3), (⟨21, by decide⟩,222), (⟨5, by decide⟩,14), (⟨14, by decide⟩,100), (⟨12, by decide⟩,74), (⟨16, by decide⟩,130), (⟨10, by decide⟩,52), (⟨18, by decide⟩,164), (⟨8, by decide⟩,34), (⟨3, by decide⟩,6)]⟩,
  ⟨(14375/2244), [(⟨6, by decide⟩,19), (⟨13, by decide⟩,86), (⟨15, by decide⟩,114), (⟨11, by decide⟩,62), (⟨17, by decide⟩,146), (⟨9, by decide⟩,42), (⟨4, by decide⟩,9), (⟨19, by decide⟩,182), (⟨1, by decide⟩,1), (⟨7, by decide⟩,26), (⟨21, by decide⟩,222), (⟨14, by decide⟩,100), (⟨12, by decide⟩,74), (⟨2, by decide⟩,3), (⟨16, by decide⟩,130), (⟨5, by decide⟩,14), (⟨10, by decide⟩,52), (⟨18, by decide⟩,164), (⟨8, by decide⟩,34), (⟨20, by decide⟩,202), (⟨3, by decide⟩,6)]⟩,
  ⟨(859/132), [(⟨11, by decide⟩,62), (⟨19, by decide⟩,182), (⟨9, by decide⟩,42), (⟨4, by decide⟩,9), (⟨1, by decide⟩,1), (⟨21, by decide⟩,222), (⟨7, by decide⟩,26), (⟨14, by decide⟩,100), (⟨16, by decide⟩,130), (⟨12, by decide⟩,74), (⟨18, by decide⟩,164), (⟨10, by decide⟩,52), (⟨2, by decide⟩,3), (⟨5, by decide⟩,14), (⟨20, by decide⟩,202), (⟨8, by decide⟩,34), (⟨3, by decide⟩,6), (⟨15, by decide⟩,115), (⟨13, by decide⟩,87), (⟨6, by decide⟩,20), (⟨17, by decide⟩,147)]⟩,
  ⟨(15395/2244), [(⟨9, by decide⟩,42), (⟨21, by decide⟩,222), (⟨4, by decide⟩,9), (⟨1, by decide⟩,1), (⟨7, by decide⟩,26), (⟨14, by decide⟩,100), (⟨16, by decide⟩,130), (⟨12, by decide⟩,74), (⟨18, by decide⟩,164), (⟨10, by decide⟩,52), (⟨5, by decide⟩,14), (⟨20, by decide⟩,202), (⟨2, by decide⟩,3), (⟨8, by decide⟩,34), (⟨15, by decide⟩,115), (⟨13, by decide⟩,87), (⟨3, by decide⟩,6), (⟨17, by decide⟩,147), (⟨6, by decide⟩,20), (⟨11, by decide⟩,63), (⟨19, by decide⟩,183)]⟩
]
private theorem ramsey22Paths8Part1_checked :
    ramseyCellCheck 29 (157/11) (731/132) (15395/2244) (⟨0, by decide⟩ : Fin 22) (7451/1848)
      ramsey22Paths8Part1 = true := by decide +kernel

private def ramsey22Paths8Part2 : List (RamseyCell 22) := [
  ⟨(11531/1584), [(⟨4, by decide⟩,9), (⟨16, by decide⟩,130), (⟨14, by decide⟩,100), (⟨7, by decide⟩,26), (⟨18, by decide⟩,164), (⟨12, by decide⟩,74), (⟨1, by decide⟩,1), (⟨20, by decide⟩,202), (⟨10, by decide⟩,52), (⟨5, by decide⟩,14), (⟨2, by decide⟩,3), (⟨8, by decide⟩,34), (⟨15, by decide⟩,115), (⟨17, by decide⟩,147), (⟨13, by decide⟩,87), (⟨19, by decide⟩,183), (⟨11, by decide⟩,63), (⟨6, by decide⟩,20), (⟨3, by decide⟩,6), (⟨21, by decide⟩,223), (⟨9, by decide⟩,43)]⟩,
  ⟨(1297/168), [(⟨20, by decide⟩,202), (⟨12, by decide⟩,74), (⟨7, by decide⟩,26), (⟨4, by decide⟩,9), (⟨10, by decide⟩,52), (⟨1, by decide⟩,1), (⟨5, by decide⟩,14), (⟨17, by decide⟩,147), (⟨15, by decide⟩,115), (⟨8, by decide⟩,34), (⟨19, by decide⟩,183), (⟨13, by decide⟩,87), (⟨2, by decide⟩,3), (⟨21, by decide⟩,223), (⟨11, by decide⟩,63), (⟨6, by decide⟩,20), (⟨3, by decide⟩,6), (⟨9, by decide⟩,43), (⟨16, by decide⟩,131), (⟨18, by decide⟩,165), (⟨14, by decide⟩,101)]⟩,
  ⟨(15107/1848), [(⟨4, by decide⟩,9), (⟨10, by decide⟩,52), (⟨17, by decide⟩,147), (⟨19, by decide⟩,183), (⟨15, by decide⟩,115), (⟨1, by decide⟩,1), (⟨21, by decide⟩,223), (⟨13, by decide⟩,87), (⟨8, by decide⟩,34), (⟨5, by decide⟩,14), (⟨11, by decide⟩,63), (⟨2, by decide⟩,3), (⟨6, by decide⟩,20), (⟨18, by decide⟩,165), (⟨16, by decide⟩,131), (⟨9, by decide⟩,43), (⟨20, by decide⟩,203), (⟨14, by decide⟩,101), (⟨3, by decide⟩,6), (⟨12, by decide⟩,75), (⟨7, by decide⟩,27)]⟩,
  ⟨(15947/1848), [(⟨13, by decide⟩,87), (⟨8, by decide⟩,34), (⟨1, by decide⟩,1), (⟨5, by decide⟩,14), (⟨11, by decide⟩,63), (⟨18, by decide⟩,165), (⟨20, by decide⟩,203), (⟨16, by decide⟩,131), (⟨2, by decide⟩,3), (⟨14, by decide⟩,101), (⟨9, by decide⟩,43), (⟨6, by decide⟩,20), (⟨12, by decide⟩,75), (⟨3, by decide⟩,6), (⟨7, by decide⟩,27), (⟨19, by decide⟩,184), (⟨17, by decide⟩,148), (⟨10, by decide⟩,53), (⟨21, by decide⟩,224), (⟨15, by decide⟩,116), (⟨4, by decide⟩,10)]⟩,
  ⟨(16787/1848), [(⟨8, by decide⟩,34), (⟨20, by decide⟩,203), (⟨18, by decide⟩,165), (⟨11, by decide⟩,63), (⟨16, by decide⟩,131), (⟨5, by decide⟩,14), (⟨1, by decide⟩,1), (⟨14, by decide⟩,101), (⟨9, by decide⟩,43), (⟨2, by decide⟩,3), (⟨6, by decide⟩,20), (⟨12, by decide⟩,75), (⟨19, by decide⟩,184), (⟨21, by decide⟩,224), (⟨17, by decide⟩,148), (⟨3, by decide⟩,6), (⟨15, by decide⟩,116), (⟨10, by decide⟩,53), (⟨7, by decide⟩,27), (⟨13, by decide⟩,88), (⟨4, by decide⟩,10)]⟩,
  ⟨(17627/1848), [(⟨14, by decide⟩,101), (⟨5, by decide⟩,14), (⟨1, by decide⟩,1), (⟨9, by decide⟩,43), (⟨21, by decide⟩,224), (⟨19, by decide⟩,184), (⟨12, by decide⟩,75), (⟨17, by decide⟩,148), (⟨6, by decide⟩,20), (⟨2, by decide⟩,3), (⟨15, by decide⟩,116), (⟨10, by decide⟩,53), (⟨3, by decide⟩,6), (⟨7, by decide⟩,27), (⟨13, by decide⟩,88), (⟨20, by decide⟩,204), (⟨18, by decide⟩,166), (⟨4, by decide⟩,10), (⟨16, by decide⟩,132), (⟨11, by decide⟩,64), (⟨8, by decide⟩,35)]⟩,
  ⟨(2269/228), [(⟨5, by decide⟩,14), (⟨17, by decide⟩,148), (⟨12, by decide⟩,75), (⟨9, by decide⟩,43), (⟨1, by decide⟩,1), (⟨15, by decide⟩,116), (⟨6, by decide⟩,20), (⟨2, by decide⟩,3), (⟨10, by decide⟩,53), (⟨20, by decide⟩,204), (⟨13, by decide⟩,88), (⟨18, by decide⟩,166), (⟨7, by decide⟩,27), (⟨3, by decide⟩,6), (⟨16, by decide⟩,132), (⟨11, by decide⟩,64), (⟨4, by decide⟩,10), (⟨8, by decide⟩,35), (⟨14, by decide⟩,102), (⟨21, by decide⟩,225), (⟨19, by decide⟩,185)]⟩,
  ⟨(26099/2508), [(⟨15, by decide⟩,116), (⟨20, by decide⟩,204), (⟨1, by decide⟩,1), (⟨6, by decide⟩,20), (⟨18, by decide⟩,166), (⟨13, by decide⟩,88), (⟨10, by decide⟩,53), (⟨2, by decide⟩,3), (⟨16, by decide⟩,132), (⟨7, by decide⟩,27), (⟨3, by decide⟩,6), (⟨11, by decide⟩,64), (⟨21, by decide⟩,225), (⟨14, by decide⟩,102), (⟨19, by decide⟩,185), (⟨8, by decide⟩,35), (⟨4, by decide⟩,10), (⟨17, by decide⟩,149), (⟨12, by decide⟩,76), (⟨5, by decide⟩,15), (⟨9, by decide⟩,44)]⟩,
  ⟨(25763/2376), [(⟨13, by decide⟩,88), (⟨6, by decide⟩,20), (⟨10, by decide⟩,53), (⟨1, by decide⟩,1), (⟨16, by decide⟩,132), (⟨21, by decide⟩,225), (⟨2, by decide⟩,3), (⟨7, by decide⟩,27), (⟨19, by decide⟩,185), (⟨14, by decide⟩,102), (⟨11, by decide⟩,64), (⟨3, by decide⟩,6), (⟨17, by decide⟩,149), (⟨8, by decide⟩,35), (⟨4, by decide⟩,10), (⟨12, by decide⟩,76), (⟨15, by decide⟩,117), (⟨20, by decide⟩,205), (⟨9, by decide⟩,44), (⟨5, by decide⟩,15), (⟨18, by decide⟩,167)]⟩,
  ⟨(22679/1980), [(⟨1, by decide⟩,1), (⟨14, by decide⟩,102), (⟨7, by decide⟩,27), (⟨11, by decide⟩,64), (⟨17, by decide⟩,149), (⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨8, by decide⟩,35), (⟨20, by decide⟩,205), (⟨15, by decide⟩,117), (⟨12, by decide⟩,76), (⟨4, by decide⟩,10), (⟨18, by decide⟩,167), (⟨9, by decide⟩,44), (⟨5, by decide⟩,15), (⟨13, by decide⟩,89), (⟨16, by decide⟩,133), (⟨21, by decide⟩,226), (⟨10, by decide⟩,54), (⟨6, by decide⟩,21), (⟨19, by decide⟩,186)]⟩,
  ⟨(26627/2244), [(⟨11, by decide⟩,64), (⟨7, by decide⟩,27), (⟨20, by decide⟩,205), (⟨1, by decide⟩,1), (⟨2, by decide⟩,3), (⟨15, by decide⟩,117), (⟨8, by decide⟩,35), (⟨12, by decide⟩,76), (⟨18, by decide⟩,167), (⟨3, by decide⟩,6), (⟨4, by decide⟩,10), (⟨9, by decide⟩,44), (⟨21, by decide⟩,226), (⟨16, by decide⟩,133), (⟨13, by decide⟩,89), (⟨5, by decide⟩,15), (⟨19, by decide⟩,186), (⟨10, by decide⟩,54), (⟨6, by decide⟩,21), (⟨14, by decide⟩,103), (⟨17, by decide⟩,150)]⟩,
  ⟨(27647/2244), [(⟨15, by decide⟩,117), (⟨18, by decide⟩,167), (⟨1, by decide⟩,1), (⟨12, by decide⟩,76), (⟨8, by decide⟩,35), (⟨21, by decide⟩,226), (⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨16, by decide⟩,133), (⟨9, by decide⟩,44), (⟨13, by decide⟩,89), (⟨19, by decide⟩,186), (⟨4, by decide⟩,10), (⟨5, by decide⟩,15), (⟨10, by decide⟩,54), (⟨17, by decide⟩,150), (⟨14, by decide⟩,103), (⟨6, by decide⟩,21), (⟨20, by decide⟩,206), (⟨11, by decide⟩,65), (⟨7, by decide⟩,28)]⟩
]
private theorem ramsey22Paths8Part2_checked :
    ramseyCellCheck 29 (157/11) (731/132) (27647/2244) (⟨0, by decide⟩ : Fin 22) (15395/2244)
      ramsey22Paths8Part2 = true := by decide +kernel

private def ramsey22Paths8Part3 : List (RamseyCell 22) := [
  ⟨(28667/2244), [(⟨8, by decide⟩,35), (⟨1, by decide⟩,1), (⟨16, by decide⟩,133), (⟨19, by decide⟩,186), (⟨2, by decide⟩,3), (⟨13, by decide⟩,89), (⟨9, by decide⟩,44), (⟨3, by decide⟩,6), (⟨4, by decide⟩,10), (⟨17, by decide⟩,150), (⟨10, by decide⟩,54), (⟨14, by decide⟩,103), (⟨20, by decide⟩,206), (⟨5, by decide⟩,15), (⟨6, by decide⟩,21), (⟨11, by decide⟩,65), (⟨18, by decide⟩,168), (⟨15, by decide⟩,118), (⟨7, by decide⟩,28), (⟨21, by decide⟩,227), (⟨12, by decide⟩,77)]⟩,
  ⟨(29687/2244), [(⟨1, by decide⟩,1), (⟨9, by decide⟩,44), (⟨2, by decide⟩,3), (⟨17, by decide⟩,150), (⟨20, by decide⟩,206), (⟨3, by decide⟩,6), (⟨14, by decide⟩,103), (⟨10, by decide⟩,54), (⟨4, by decide⟩,10), (⟨5, by decide⟩,15), (⟨18, by decide⟩,168), (⟨11, by decide⟩,65), (⟨15, by decide⟩,118), (⟨21, by decide⟩,227), (⟨6, by decide⟩,21), (⟨7, by decide⟩,28), (⟨12, by decide⟩,77), (⟨19, by decide⟩,187), (⟨16, by decide⟩,134), (⟨8, by decide⟩,36), (⟨13, by decide⟩,90)]⟩,
  ⟨(30707/2244), [(⟨1, by decide⟩,1), (⟨14, by decide⟩,103), (⟨2, by decide⟩,3), (⟨10, by decide⟩,54), (⟨3, by decide⟩,6), (⟨18, by decide⟩,168), (⟨21, by decide⟩,227), (⟨4, by decide⟩,10), (⟨15, by decide⟩,118), (⟨11, by decide⟩,65), (⟨5, by decide⟩,15), (⟨6, by decide⟩,21), (⟨19, by decide⟩,187), (⟨12, by decide⟩,77), (⟨16, by decide⟩,134), (⟨7, by decide⟩,28), (⟨8, by decide⟩,36), (⟨13, by decide⟩,90), (⟨20, by decide⟩,207), (⟨17, by decide⟩,151), (⟨9, by decide⟩,45)]⟩,
  ⟨(26123/1848), [(⟨1, by decide⟩,1), (⟨2, by decide⟩,3), (⟨15, by decide⟩,118), (⟨3, by decide⟩,6), (⟨11, by decide⟩,65), (⟨4, by decide⟩,10), (⟨19, by decide⟩,187), (⟨5, by decide⟩,15), (⟨16, by decide⟩,134), (⟨12, by decide⟩,77), (⟨6, by decide⟩,21), (⟨7, by decide⟩,28), (⟨20, by decide⟩,207), (⟨13, by decide⟩,90), (⟨17, by decide⟩,151), (⟨8, by decide⟩,36), (⟨9, by decide⟩,45), (⟨14, by decide⟩,104), (⟨21, by decide⟩,228), (⟨18, by decide⟩,169), (⟨10, by decide⟩,55)]⟩,
  ⟨(26963/1848), [(⟨1, by decide⟩,1), (⟨2, by decide⟩,3), (⟨16, by decide⟩,134), (⟨3, by decide⟩,6), (⟨4, by decide⟩,10), (⟨12, by decide⟩,77), (⟨5, by decide⟩,15), (⟨20, by decide⟩,207), (⟨6, by decide⟩,21), (⟨17, by decide⟩,151), (⟨13, by decide⟩,90), (⟨7, by decide⟩,28), (⟨8, by decide⟩,36), (⟨21, by decide⟩,228), (⟨14, by decide⟩,104), (⟨18, by decide⟩,169), (⟨9, by decide⟩,45), (⟨10, by decide⟩,55), (⟨15, by decide⟩,119), (⟨19, by decide⟩,188), (⟨11, by decide⟩,66)]⟩,
  ⟨(27803/1848), [(⟨2, by decide⟩,3), (⟨3, by decide⟩,6), (⟨17, by decide⟩,151), (⟨4, by decide⟩,10), (⟨5, by decide⟩,15), (⟨13, by decide⟩,90), (⟨6, by decide⟩,21), (⟨21, by decide⟩,228), (⟨7, by decide⟩,28), (⟨18, by decide⟩,169), (⟨14, by decide⟩,104), (⟨8, by decide⟩,36), (⟨9, by decide⟩,45), (⟨15, by decide⟩,119), (⟨19, by decide⟩,188), (⟨10, by decide⟩,55), (⟨11, by decide⟩,66), (⟨16, by decide⟩,135), (⟨20, by decide⟩,208), (⟨12, by decide⟩,78), (⟨1, by decide⟩,2)]⟩,
  ⟨(16547/1056), [(⟨4, by decide⟩,10), (⟨18, by decide⟩,169), (⟨5, by decide⟩,15), (⟨6, by decide⟩,21), (⟨14, by decide⟩,104), (⟨7, by decide⟩,28), (⟨8, by decide⟩,36), (⟨19, by decide⟩,188), (⟨15, by decide⟩,119), (⟨9, by decide⟩,45), (⟨10, by decide⟩,55), (⟨16, by decide⟩,135), (⟨20, by decide⟩,208), (⟨11, by decide⟩,66), (⟨12, by decide⟩,78), (⟨17, by decide⟩,152), (⟨21, by decide⟩,229), (⟨13, by decide⟩,91), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨3, by decide⟩,7)]⟩,
  ⟨(34259/2112), [(⟨15, by decide⟩,119), (⟨7, by decide⟩,28), (⟨8, by decide⟩,36), (⟨20, by decide⟩,208), (⟨9, by decide⟩,45), (⟨16, by decide⟩,135), (⟨10, by decide⟩,55), (⟨11, by decide⟩,66), (⟨21, by decide⟩,229), (⟨17, by decide⟩,152), (⟨12, by decide⟩,78), (⟨18, by decide⟩,170), (⟨13, by decide⟩,91), (⟨14, by decide⟩,105), (⟨19, by decide⟩,189), (⟨3, by decide⟩,7), (⟨4, by decide⟩,11), (⟨2, by decide⟩,4), (⟨5, by decide⟩,16), (⟨1, by decide⟩,2), (⟨6, by decide⟩,22)]⟩,
  ⟨(6607/396), [(⟨8, by decide⟩,36), (⟨16, by decide⟩,135), (⟨9, by decide⟩,45), (⟨21, by decide⟩,229), (⟨10, by decide⟩,55), (⟨17, by decide⟩,152), (⟨11, by decide⟩,66), (⟨12, by decide⟩,78), (⟨18, by decide⟩,170), (⟨13, by decide⟩,91), (⟨19, by decide⟩,189), (⟨14, by decide⟩,105), (⟨15, by decide⟩,120), (⟨4, by decide⟩,11), (⟨3, by decide⟩,7), (⟨20, by decide⟩,209), (⟨5, by decide⟩,16), (⟨2, by decide⟩,4), (⟨6, by decide⟩,22), (⟨1, by decide⟩,2), (⟨7, by decide⟩,29)]⟩,
  ⟨(617/36), [(⟨11, by decide⟩,66), (⟨18, by decide⟩,170), (⟨12, by decide⟩,78), (⟨13, by decide⟩,91), (⟨19, by decide⟩,189), (⟨14, by decide⟩,105), (⟨20, by decide⟩,209), (⟨15, by decide⟩,120), (⟨16, by decide⟩,136), (⟨5, by decide⟩,16), (⟨21, by decide⟩,230), (⟨6, by decide⟩,22), (⟨4, by decide⟩,11), (⟨7, by decide⟩,29), (⟨3, by decide⟩,7), (⟨8, by decide⟩,37), (⟨2, by decide⟩,4), (⟨9, by decide⟩,46), (⟨1, by decide⟩,2), (⟨17, by decide⟩,153), (⟨10, by decide⟩,56)]⟩,
  ⟨(25547/1452), [(⟨19, by decide⟩,189), (⟨13, by decide⟩,91), (⟨14, by decide⟩,105), (⟨20, by decide⟩,209), (⟨15, by decide⟩,120), (⟨21, by decide⟩,230), (⟨16, by decide⟩,136), (⟨17, by decide⟩,153), (⟨6, by decide⟩,22), (⟨7, by decide⟩,29), (⟨5, by decide⟩,16), (⟨8, by decide⟩,37), (⟨4, by decide⟩,11), (⟨9, by decide⟩,46), (⟨3, by decide⟩,7), (⟨10, by decide⟩,56), (⟨2, by decide⟩,4), (⟨18, by decide⟩,171), (⟨11, by decide⟩,67), (⟨1, by decide⟩,2), (⟨12, by decide⟩,79)]⟩,
  ⟨(26207/1452), [(⟨15, by decide⟩,120), (⟨16, by decide⟩,136), (⟨17, by decide⟩,153), (⟨18, by decide⟩,171), (⟨7, by decide⟩,29), (⟨8, by decide⟩,37), (⟨6, by decide⟩,22), (⟨9, by decide⟩,46), (⟨19, by decide⟩,190), (⟨5, by decide⟩,16), (⟨10, by decide⟩,56), (⟨4, by decide⟩,11), (⟨11, by decide⟩,67), (⟨3, by decide⟩,7), (⟨12, by decide⟩,79), (⟨20, by decide⟩,210), (⟨2, by decide⟩,4), (⟨13, by decide⟩,92), (⟨1, by decide⟩,2), (⟨14, by decide⟩,106), (⟨21, by decide⟩,231)]⟩
]
private theorem ramsey22Paths8Part3_checked :
    ramseyCellCheck 29 (157/11) (731/132) (26207/1452) (⟨0, by decide⟩ : Fin 22) (27647/2244)
      ramsey22Paths8Part3 = true := by decide +kernel

private def ramsey22Paths8Part4 : List (RamseyCell 22) := [
  ⟨(39035/2112), [(⟨17, by decide⟩,153), (⟨18, by decide⟩,171), (⟨19, by decide⟩,190), (⟨8, by decide⟩,37), (⟨9, by decide⟩,46), (⟨7, by decide⟩,29), (⟨10, by decide⟩,56), (⟨6, by decide⟩,22), (⟨11, by decide⟩,67), (⟨5, by decide⟩,16), (⟨12, by decide⟩,79), (⟨4, by decide⟩,11), (⟨20, by decide⟩,210), (⟨13, by decide⟩,92), (⟨3, by decide⟩,7), (⟨14, by decide⟩,106), (⟨2, by decide⟩,4), (⟨21, by decide⟩,231), (⟨15, by decide⟩,121), (⟨1, by decide⟩,2), (⟨16, by decide⟩,137)]⟩,
  ⟨(2467/132), [(⟨18, by decide⟩,171), (⟨19, by decide⟩,190), (⟨20, by decide⟩,210), (⟨9, by decide⟩,46), (⟨8, by decide⟩,37), (⟨10, by decide⟩,56), (⟨7, by decide⟩,29), (⟨11, by decide⟩,67), (⟨6, by decide⟩,22), (⟨12, by decide⟩,79), (⟨5, by decide⟩,16), (⟨13, by decide⟩,92), (⟨4, by decide⟩,11), (⟨21, by decide⟩,231), (⟨14, by decide⟩,106), (⟨3, by decide⟩,7), (⟨15, by decide⟩,121), (⟨2, by decide⟩,4), (⟨16, by decide⟩,137), (⟨1, by decide⟩,2), (⟨17, by decide⟩,154)]⟩,
  ⟨(44903/2376), [(⟨19, by decide⟩,190), (⟨20, by decide⟩,210), (⟨9, by decide⟩,46), (⟨10, by decide⟩,56), (⟨8, by decide⟩,37), (⟨11, by decide⟩,67), (⟨7, by decide⟩,29), (⟨12, by decide⟩,79), (⟨6, by decide⟩,22), (⟨13, by decide⟩,92), (⟨5, by decide⟩,16), (⟨21, by decide⟩,231), (⟨14, by decide⟩,106), (⟨4, by decide⟩,11), (⟨15, by decide⟩,121), (⟨3, by decide⟩,7), (⟨16, by decide⟩,137), (⟨2, by decide⟩,4), (⟨17, by decide⟩,154), (⟨1, by decide⟩,2), (⟨18, by decide⟩,172)]⟩,
  ⟨(4357/228), [(⟨20, by decide⟩,210), (⟨21, by decide⟩,231), (⟨10, by decide⟩,56), (⟨9, by decide⟩,46), (⟨11, by decide⟩,67), (⟨8, by decide⟩,37), (⟨12, by decide⟩,79), (⟨7, by decide⟩,29), (⟨13, by decide⟩,92), (⟨6, by decide⟩,22), (⟨14, by decide⟩,106), (⟨5, by decide⟩,16), (⟨15, by decide⟩,121), (⟨4, by decide⟩,11), (⟨16, by decide⟩,137), (⟨3, by decide⟩,7), (⟨17, by decide⟩,154), (⟨2, by decide⟩,4), (⟨18, by decide⟩,172), (⟨1, by decide⟩,2), (⟨19, by decide⟩,191)]⟩,
  ⟨(51011/2640), [(⟨21, by decide⟩,231), (⟨10, by decide⟩,56), (⟨11, by decide⟩,67), (⟨9, by decide⟩,46), (⟨12, by decide⟩,79), (⟨8, by decide⟩,37), (⟨13, by decide⟩,92), (⟨7, by decide⟩,29), (⟨14, by decide⟩,106), (⟨6, by decide⟩,22), (⟨15, by decide⟩,121), (⟨5, by decide⟩,16), (⟨16, by decide⟩,137), (⟨4, by decide⟩,11), (⟨17, by decide⟩,154), (⟨3, by decide⟩,7), (⟨18, by decide⟩,172), (⟨2, by decide⟩,4), (⟨19, by decide⟩,191), (⟨1, by decide⟩,2), (⟨20, by decide⟩,211)]⟩,
  ⟨(54155/2772), [(⟨11, by decide⟩,67), (⟨10, by decide⟩,56), (⟨12, by decide⟩,79), (⟨9, by decide⟩,46), (⟨13, by decide⟩,92), (⟨8, by decide⟩,37), (⟨14, by decide⟩,106), (⟨7, by decide⟩,29), (⟨15, by decide⟩,121), (⟨6, by decide⟩,22), (⟨16, by decide⟩,137), (⟨5, by decide⟩,16), (⟨17, by decide⟩,154), (⟨4, by decide⟩,11), (⟨18, by decide⟩,172), (⟨3, by decide⟩,7), (⟨19, by decide⟩,191), (⟨2, by decide⟩,4), (⟨20, by decide⟩,211), (⟨1, by decide⟩,2), (⟨21, by decide⟩,232)]⟩,
  ⟨(52211/2640), [(⟨11, by decide⟩,67), (⟨12, by decide⟩,79), (⟨10, by decide⟩,56), (⟨13, by decide⟩,92), (⟨9, by decide⟩,46), (⟨14, by decide⟩,106), (⟨8, by decide⟩,37), (⟨15, by decide⟩,121), (⟨7, by decide⟩,29), (⟨16, by decide⟩,137), (⟨6, by decide⟩,22), (⟨17, by decide⟩,154), (⟨5, by decide⟩,16), (⟨18, by decide⟩,172), (⟨4, by decide⟩,11), (⟨19, by decide⟩,191), (⟨3, by decide⟩,7), (⟨20, by decide⟩,211), (⟨2, by decide⟩,4), (⟨21, by decide⟩,232), (⟨1, by decide⟩,2)]⟩,
  ⟨(50207/2508), [(⟨7, by decide⟩,29), (⟨17, by decide⟩,154), (⟨6, by decide⟩,22), (⟨18, by decide⟩,172), (⟨5, by decide⟩,16), (⟨19, by decide⟩,191), (⟨4, by decide⟩,11), (⟨20, by decide⟩,211), (⟨3, by decide⟩,7), (⟨21, by decide⟩,232), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨12, by decide⟩,80), (⟨11, by decide⟩,68), (⟨13, by decide⟩,93), (⟨10, by decide⟩,57), (⟨14, by decide⟩,107), (⟨9, by decide⟩,47), (⟨15, by decide⟩,122), (⟨8, by decide⟩,38), (⟨16, by decide⟩,138)]⟩,
  ⟨(48143/2376), [(⟨7, by decide⟩,29), (⟨18, by decide⟩,172), (⟨6, by decide⟩,22), (⟨19, by decide⟩,191), (⟨5, by decide⟩,16), (⟨20, by decide⟩,211), (⟨4, by decide⟩,11), (⟨21, by decide⟩,232), (⟨3, by decide⟩,7), (⟨2, by decide⟩,4), (⟨1, by decide⟩,2), (⟨12, by decide⟩,80), (⟨13, by decide⟩,93), (⟨11, by decide⟩,68), (⟨14, by decide⟩,107), (⟨10, by decide⟩,57), (⟨15, by decide⟩,122), (⟨9, by decide⟩,47), (⟨16, by decide⟩,138), (⟨8, by decide⟩,38), (⟨17, by decide⟩,155)]⟩,
  ⟨(2707/132), [(⟨6, by decide⟩,22), (⟨20, by decide⟩,211), (⟨5, by decide⟩,16), (⟨21, by decide⟩,232), (⟨4, by decide⟩,11), (⟨3, by decide⟩,7), (⟨2, by decide⟩,4), (⟨13, by decide⟩,93), (⟨12, by decide⟩,80), (⟨14, by decide⟩,107), (⟨11, by decide⟩,68), (⟨15, by decide⟩,122), (⟨10, by decide⟩,57), (⟨16, by decide⟩,138), (⟨1, by decide⟩,2), (⟨9, by decide⟩,47), (⟨17, by decide⟩,155), (⟨8, by decide⟩,38), (⟨18, by decide⟩,173), (⟨7, by decide⟩,30), (⟨19, by decide⟩,192)]⟩,
  ⟨(3781/180), [(⟨5, by decide⟩,16), (⟨4, by decide⟩,11), (⟨3, by decide⟩,7), (⟨14, by decide⟩,107), (⟨13, by decide⟩,93), (⟨15, by decide⟩,122), (⟨12, by decide⟩,80), (⟨16, by decide⟩,138), (⟨11, by decide⟩,68), (⟨17, by decide⟩,155), (⟨2, by decide⟩,4), (⟨10, by decide⟩,57), (⟨18, by decide⟩,173), (⟨9, by decide⟩,47), (⟨19, by decide⟩,192), (⟨8, by decide⟩,38), (⟨20, by decide⟩,212), (⟨1, by decide⟩,2), (⟨7, by decide⟩,30), (⟨21, by decide⟩,233), (⟨6, by decide⟩,23)]⟩,
  ⟨(54035/2508), [(⟨5, by decide⟩,16), (⟨4, by decide⟩,11), (⟨15, by decide⟩,122), (⟨14, by decide⟩,107), (⟨16, by decide⟩,138), (⟨13, by decide⟩,93), (⟨17, by decide⟩,155), (⟨12, by decide⟩,80), (⟨18, by decide⟩,173), (⟨3, by decide⟩,7), (⟨11, by decide⟩,68), (⟨19, by decide⟩,192), (⟨10, by decide⟩,57), (⟨20, by decide⟩,212), (⟨9, by decide⟩,47), (⟨21, by decide⟩,233), (⟨2, by decide⟩,4), (⟨8, by decide⟩,38), (⟨7, by decide⟩,30), (⟨1, by decide⟩,2), (⟨6, by decide⟩,23)]⟩
]
private theorem ramsey22Paths8Part4_checked :
    ramseyCellCheck 29 (157/11) (731/132) (54035/2508) (⟨0, by decide⟩ : Fin 22) (26207/1452)
      ramsey22Paths8Part4 = true := by decide +kernel

private def ramsey22Paths8Part5 : List (RamseyCell 22) := [
  ⟨(17483/792), [(⟨13, by decide⟩,93), (⟨20, by decide⟩,212), (⟨12, by decide⟩,80), (⟨21, by decide⟩,233), (⟨4, by decide⟩,11), (⟨11, by decide⟩,68), (⟨10, by decide⟩,57), (⟨3, by decide⟩,7), (⟨9, by decide⟩,47), (⟨8, by decide⟩,38), (⟨2, by decide⟩,4), (⟨7, by decide⟩,30), (⟨1, by decide⟩,2), (⟨6, by decide⟩,23), (⟨5, by decide⟩,17), (⟨16, by decide⟩,139), (⟨17, by decide⟩,156), (⟨15, by decide⟩,123), (⟨18, by decide⟩,174), (⟨14, by decide⟩,108), (⟨19, by decide⟩,193)]⟩,
  ⟨(17843/792), [(⟨4, by decide⟩,11), (⟨10, by decide⟩,57), (⟨9, by decide⟩,47), (⟨3, by decide⟩,7), (⟨8, by decide⟩,38), (⟨2, by decide⟩,4), (⟨7, by decide⟩,30), (⟨6, by decide⟩,23), (⟨17, by decide⟩,156), (⟨18, by decide⟩,174), (⟨16, by decide⟩,139), (⟨19, by decide⟩,193), (⟨1, by decide⟩,2), (⟨15, by decide⟩,123), (⟨20, by decide⟩,213), (⟨14, by decide⟩,108), (⟨21, by decide⟩,234), (⟨13, by decide⟩,94), (⟨5, by decide⟩,17), (⟨12, by decide⟩,81), (⟨11, by decide⟩,69)]⟩,
  ⟨(18203/792), [(⟨9, by decide⟩,47), (⟨3, by decide⟩,7), (⟨8, by decide⟩,38), (⟨7, by decide⟩,30), (⟨18, by decide⟩,174), (⟨19, by decide⟩,193), (⟨17, by decide⟩,156), (⟨20, by decide⟩,213), (⟨2, by decide⟩,4), (⟨16, by decide⟩,139), (⟨21, by decide⟩,234), (⟨15, by decide⟩,123), (⟨14, by decide⟩,108), (⟨6, by decide⟩,23), (⟨13, by decide⟩,94), (⟨12, by decide⟩,81), (⟨1, by decide⟩,2), (⟨5, by decide⟩,17), (⟨11, by decide⟩,69), (⟨10, by decide⟩,58), (⟨4, by decide⟩,12)]⟩,
  ⟨(43583/1848), [(⟨8, by decide⟩,38), (⟨19, by decide⟩,193), (⟨20, by decide⟩,213), (⟨18, by decide⟩,174), (⟨21, by decide⟩,234), (⟨17, by decide⟩,156), (⟨3, by decide⟩,7), (⟨16, by decide⟩,139), (⟨15, by decide⟩,123), (⟨7, by decide⟩,30), (⟨14, by decide⟩,108), (⟨13, by decide⟩,94), (⟨2, by decide⟩,4), (⟨6, by decide⟩,23), (⟨12, by decide⟩,81), (⟨11, by decide⟩,69), (⟨5, by decide⟩,17), (⟨1, by decide⟩,2), (⟨10, by decide⟩,58), (⟨9, by decide⟩,48), (⟨4, by decide⟩,12)]⟩,
  ⟨(9535/396), [(⟨14, by decide⟩,108), (⟨3, by decide⟩,7), (⟨7, by decide⟩,30), (⟨13, by decide⟩,94), (⟨12, by decide⟩,81), (⟨6, by decide⟩,23), (⟨2, by decide⟩,4), (⟨11, by decide⟩,69), (⟨10, by decide⟩,58), (⟨5, by decide⟩,17), (⟨1, by decide⟩,2), (⟨20, by decide⟩,214), (⟨9, by decide⟩,48), (⟨21, by decide⟩,235), (⟨19, by decide⟩,194), (⟨18, by decide⟩,175), (⟨17, by decide⟩,157), (⟨4, by decide⟩,12), (⟨16, by decide⟩,140), (⟨8, by decide⟩,39), (⟨15, by decide⟩,124)]⟩,
  ⟨(9715/396), [(⟨7, by decide⟩,30), (⟨3, by decide⟩,7), (⟨12, by decide⟩,81), (⟨11, by decide⟩,69), (⟨6, by decide⟩,23), (⟨2, by decide⟩,4), (⟨21, by decide⟩,235), (⟨10, by decide⟩,58), (⟨20, by decide⟩,214), (⟨19, by decide⟩,194), (⟨18, by decide⟩,175), (⟨5, by decide⟩,17), (⟨17, by decide⟩,157), (⟨9, by decide⟩,48), (⟨16, by decide⟩,140), (⟨1, by decide⟩,2), (⟨15, by decide⟩,124), (⟨4, by decide⟩,12), (⟨8, by decide⟩,39), (⟨14, by decide⟩,109), (⟨13, by decide⟩,95)]⟩,
  ⟨(42947/1716), [(⟨3, by decide⟩,7), (⟨21, by decide⟩,235), (⟨20, by decide⟩,214), (⟨11, by decide⟩,69), (⟨19, by decide⟩,194), (⟨6, by decide⟩,23), (⟨18, by decide⟩,175), (⟨17, by decide⟩,157), (⟨10, by decide⟩,58), (⟨2, by decide⟩,4), (⟨16, by decide⟩,140), (⟨5, by decide⟩,17), (⟨9, by decide⟩,48), (⟨15, by decide⟩,124), (⟨14, by decide⟩,109), (⟨1, by decide⟩,2), (⟨8, by decide⟩,39), (⟨4, by decide⟩,12), (⟨13, by decide⟩,95), (⟨12, by decide⟩,82), (⟨7, by decide⟩,31)]⟩,
  ⟨(43727/1716), [(⟨6, by decide⟩,23), (⟨10, by decide⟩,58), (⟨16, by decide⟩,140), (⟨15, by decide⟩,124), (⟨2, by decide⟩,4), (⟨9, by decide⟩,48), (⟨5, by decide⟩,17), (⟨14, by decide⟩,109), (⟨13, by decide⟩,95), (⟨8, by decide⟩,39), (⟨1, by decide⟩,2), (⟨4, by decide⟩,12), (⟨21, by decide⟩,236), (⟨12, by decide⟩,82), (⟨20, by decide⟩,215), (⟨7, by decide⟩,31), (⟨19, by decide⟩,195), (⟨18, by decide⟩,176), (⟨11, by decide⟩,70), (⟨3, by decide⟩,8), (⟨17, by decide⟩,158)]⟩,
  ⟨(10255/396), [(⟨6, by decide⟩,23), (⟨15, by decide⟩,124), (⟨14, by decide⟩,109), (⟨9, by decide⟩,48), (⟨2, by decide⟩,4), (⟨5, by decide⟩,17), (⟨13, by decide⟩,95), (⟨8, by decide⟩,39), (⟨21, by decide⟩,236), (⟨20, by decide⟩,215), (⟨12, by decide⟩,82), (⟨19, by decide⟩,195), (⟨4, by decide⟩,12), (⟨1, by decide⟩,2), (⟨18, by decide⟩,176), (⟨7, by decide⟩,31), (⟨11, by decide⟩,70), (⟨17, by decide⟩,158), (⟨16, by decide⟩,141), (⟨3, by decide⟩,8), (⟨10, by decide⟩,59)]⟩,
  ⟨(10435/396), [(⟨9, by decide⟩,48), (⟨21, by decide⟩,236), (⟨13, by decide⟩,95), (⟨20, by decide⟩,215), (⟨5, by decide⟩,17), (⟨2, by decide⟩,4), (⟨19, by decide⟩,195), (⟨8, by decide⟩,39), (⟨12, by decide⟩,82), (⟨18, by decide⟩,176), (⟨17, by decide⟩,158), (⟨4, by decide⟩,12), (⟨11, by decide⟩,70), (⟨1, by decide⟩,2), (⟨7, by decide⟩,31), (⟨16, by decide⟩,141), (⟨15, by decide⟩,125), (⟨10, by decide⟩,59), (⟨3, by decide⟩,8), (⟨6, by decide⟩,24), (⟨14, by decide⟩,110)]⟩,
  ⟨(45995/1716), [(⟨19, by decide⟩,195), (⟨18, by decide⟩,176), (⟨5, by decide⟩,17), (⟨12, by decide⟩,82), (⟨2, by decide⟩,4), (⟨8, by decide⟩,39), (⟨17, by decide⟩,158), (⟨16, by decide⟩,141), (⟨11, by decide⟩,70), (⟨4, by decide⟩,12), (⟨7, by decide⟩,31), (⟨15, by decide⟩,125), (⟨1, by decide⟩,2), (⟨10, by decide⟩,59), (⟨14, by decide⟩,110), (⟨21, by decide⟩,237), (⟨6, by decide⟩,24), (⟨3, by decide⟩,8), (⟨20, by decide⟩,216), (⟨9, by decide⟩,49), (⟨13, by decide⟩,96)]⟩,
  ⟨(46775/1716), [(⟨5, by decide⟩,17), (⟨8, by decide⟩,39), (⟨16, by decide⟩,141), (⟨2, by decide⟩,4), (⟨11, by decide⟩,70), (⟨15, by decide⟩,125), (⟨7, by decide⟩,31), (⟨4, by decide⟩,12), (⟨21, by decide⟩,237), (⟨10, by decide⟩,59), (⟨14, by decide⟩,110), (⟨1, by decide⟩,2), (⟨20, by decide⟩,216), (⟨19, by decide⟩,196), (⟨6, by decide⟩,24), (⟨13, by decide⟩,96), (⟨9, by decide⟩,49), (⟨3, by decide⟩,8), (⟨18, by decide⟩,177), (⟨17, by decide⟩,159), (⟨12, by decide⟩,83)]⟩
]
private theorem ramsey22Paths8Part5_checked :
    ramseyCellCheck 29 (157/11) (731/132) (46775/1716) (⟨0, by decide⟩ : Fin 22) (54035/2508)
      ramsey22Paths8Part5 = true := by decide +kernel

private def ramsey22Paths8Part6 : List (RamseyCell 22) := [
  ⟨(47555/1716), [(⟨11, by decide⟩,70), (⟨15, by decide⟩,125), (⟨2, by decide⟩,4), (⟨21, by decide⟩,237), (⟨20, by decide⟩,216), (⟨7, by decide⟩,31), (⟨14, by decide⟩,110), (⟨10, by decide⟩,59), (⟨4, by decide⟩,12), (⟨19, by decide⟩,196), (⟨18, by decide⟩,177), (⟨13, by decide⟩,96), (⟨1, by decide⟩,2), (⟨6, by decide⟩,24), (⟨9, by decide⟩,49), (⟨17, by decide⟩,159), (⟨3, by decide⟩,8), (⟨12, by decide⟩,83), (⟨16, by decide⟩,142), (⟨8, by decide⟩,40), (⟨5, by decide⟩,18)]⟩,
  ⟨(48335/1716), [(⟨19, by decide⟩,196), (⟨14, by decide⟩,110), (⟨2, by decide⟩,4), (⟨7, by decide⟩,31), (⟨10, by decide⟩,59), (⟨18, by decide⟩,177), (⟨4, by decide⟩,12), (⟨13, by decide⟩,96), (⟨17, by decide⟩,159), (⟨9, by decide⟩,49), (⟨6, by decide⟩,24), (⟨1, by decide⟩,2), (⟨12, by decide⟩,83), (⟨16, by decide⟩,142), (⟨3, by decide⟩,8), (⟨21, by decide⟩,238), (⟨8, by decide⟩,40), (⟨15, by decide⟩,126), (⟨11, by decide⟩,71), (⟨20, by decide⟩,217), (⟨5, by decide⟩,18)]⟩,
  ⟨(4465/156), [(⟨7, by decide⟩,31), (⟨2, by decide⟩,4), (⟨13, by decide⟩,96), (⟨17, by decide⟩,159), (⟨4, by decide⟩,12), (⟨9, by decide⟩,49), (⟨16, by decide⟩,142), (⟨12, by decide⟩,83), (⟨21, by decide⟩,238), (⟨6, by decide⟩,24), (⟨1, by decide⟩,2), (⟨20, by decide⟩,217), (⟨15, by decide⟩,126), (⟨3, by decide⟩,8), (⟨8, by decide⟩,40), (⟨11, by decide⟩,71), (⟨19, by decide⟩,197), (⟨5, by decide⟩,18), (⟨14, by decide⟩,111), (⟨18, by decide⟩,178), (⟨10, by decide⟩,60)]⟩,
  ⟨29, [(⟨2, by decide⟩,4), (⟨21, by decide⟩,238), (⟨16, by decide⟩,142), (⟨4, by decide⟩,12), (⟨9, by decide⟩,49), (⟨12, by decide⟩,83), (⟨20, by decide⟩,217), (⟨6, by decide⟩,24), (⟨15, by decide⟩,126), (⟨19, by decide⟩,197), (⟨1, by decide⟩,2), (⟨11, by decide⟩,71), (⟨8, by decide⟩,40), (⟨3, by decide⟩,8), (⟨14, by decide⟩,111), (⟨18, by decide⟩,178), (⟨5, by decide⟩,18), (⟨10, by decide⟩,60), (⟨17, by decide⟩,160), (⟨13, by decide⟩,97), (⟨7, by decide⟩,32)]⟩
]
private theorem ramsey22Paths8Part6_checked :
    ramseyCellCheck 29 (157/11) (731/132) 29 (⟨0, by decide⟩ : Fin 22) (46775/1716)
      ramsey22Paths8Part6 = true := by decide +kernel

private def ramsey22Join8Part0 := ramsey22Paths8Part0 ++ ramsey22Paths8Part1
private theorem ramsey22Join8Part0_checked :
    ramseyCellCheck 29 (157/11) (731/132) (15395/2244) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join8Part0 = true := ramseyCellCheck_append ramsey22Paths8Part0_checked ramsey22Paths8Part1_checked

private def ramsey22Join8Part1 := ramsey22Paths8Part2 ++ ramsey22Paths8Part3
private theorem ramsey22Join8Part1_checked :
    ramseyCellCheck 29 (157/11) (731/132) (26207/1452) (⟨0, by decide⟩ : Fin 22) (15395/2244)
      ramsey22Join8Part1 = true := ramseyCellCheck_append ramsey22Paths8Part2_checked ramsey22Paths8Part3_checked

private def ramsey22Join8Part2 := ramsey22Paths8Part4 ++ ramsey22Paths8Part5
private theorem ramsey22Join8Part2_checked :
    ramseyCellCheck 29 (157/11) (731/132) (46775/1716) (⟨0, by decide⟩ : Fin 22) (26207/1452)
      ramsey22Join8Part2 = true := ramseyCellCheck_append ramsey22Paths8Part4_checked ramsey22Paths8Part5_checked

private def ramsey22Join8Part3 := ramsey22Join8Part0 ++ ramsey22Join8Part1
private theorem ramsey22Join8Part3_checked :
    ramseyCellCheck 29 (157/11) (731/132) (26207/1452) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join8Part3 = true := ramseyCellCheck_append ramsey22Join8Part0_checked ramsey22Join8Part1_checked

private def ramsey22Join8Part4 := ramsey22Join8Part2 ++ ramsey22Paths8Part6
private theorem ramsey22Join8Part4_checked :
    ramseyCellCheck 29 (157/11) (731/132) 29 (⟨0, by decide⟩ : Fin 22) (26207/1452)
      ramsey22Join8Part4 = true := ramseyCellCheck_append ramsey22Join8Part2_checked ramsey22Paths8Part6_checked

private def ramsey22Join8Part5 := ramsey22Join8Part3 ++ ramsey22Join8Part4
private theorem ramsey22Join8Part5_checked :
    ramseyCellCheck 29 (157/11) (731/132) 29 (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join8Part5 = true := ramseyCellCheck_append ramsey22Join8Part3_checked ramsey22Join8Part4_checked

private theorem ramsey22Row8 : ramseyMaxGap 29 22 (157/11) = (731/132) := by
  apply le_antisymm
  · have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramsey22Join8Part5_checked
    have h := ramseyBound_of_numericCover 29 (157/11) (731/132) 22 (by norm_num)
      (by decide) (by norm_num) hcover
    norm_num at h
    exact h
  · apply ramsey22Witness (p := 29) (q := (157/11)) (beta := (859/132))
      (left := (676/33)) (right := (1145/44)) <;> try norm_num
    intro k
    fin_cases k
    · exact ⟨0, by norm_num [ramseyLiftValue]⟩
    · exact ⟨1, by norm_num [ramseyLiftValue]⟩
    · exact ⟨3, by norm_num [ramseyLiftValue]⟩
    · exact ⟨6, by norm_num [ramseyLiftValue]⟩
    · exact ⟨9, by norm_num [ramseyLiftValue]⟩
    · exact ⟨14, by norm_num [ramseyLiftValue]⟩
    · exact ⟨20, by norm_num [ramseyLiftValue]⟩
    · exact ⟨26, by norm_num [ramseyLiftValue]⟩
    · exact ⟨34, by norm_num [ramseyLiftValue]⟩
    · exact ⟨42, by norm_num [ramseyLiftValue]⟩
    · exact ⟨52, by norm_num [ramseyLiftValue]⟩
    · exact ⟨63, by norm_num [ramseyLiftValue]⟩
    · exact ⟨74, by norm_num [ramseyLiftValue]⟩
    · exact ⟨87, by norm_num [ramseyLiftValue]⟩
    · exact ⟨100, by norm_num [ramseyLiftValue]⟩
    · exact ⟨115, by norm_num [ramseyLiftValue]⟩
    · exact ⟨130, by norm_num [ramseyLiftValue]⟩
    · exact ⟨147, by norm_num [ramseyLiftValue]⟩
    · exact ⟨164, by norm_num [ramseyLiftValue]⟩
    · exact ⟨182, by norm_num [ramseyLiftValue]⟩
    · exact ⟨202, by norm_num [ramseyLiftValue]⟩
    · exact ⟨222, by norm_num [ramseyLiftValue]⟩

private def ramsey22Paths9Part0 : List (RamseyCell 22) := [
  ⟨(33/52), [(⟨17, by decide⟩,33), (⟨18, by decide⟩,37), (⟨5, by decide⟩,3), (⟨4, by decide⟩,2), (⟨11, by decide⟩,14), (⟨15, by decide⟩,26), (⟨20, by decide⟩,46), (⟨7, by decide⟩,6), (⟨2, by decide⟩,1), (⟨12, by decide⟩,17), (⟨10, by decide⟩,12), (⟨14, by decide⟩,23), (⟨8, by decide⟩,8), (⟨13, by decide⟩,20), (⟨21, by decide⟩,51), (⟨9, by decide⟩,10), (⟨16, by decide⟩,30), (⟨19, by decide⟩,42), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2)]⟩,
  ⟨(63/44), [(⟨4, by decide⟩,2), (⟨7, by decide⟩,6), (⟨21, by decide⟩,51), (⟨12, by decide⟩,17), (⟨14, by decide⟩,23), (⟨10, by decide⟩,12), (⟨19, by decide⟩,42), (⟨13, by decide⟩,20), (⟨16, by decide⟩,30), (⟨8, by decide⟩,8), (⟨2, by decide⟩,1), (⟨9, by decide⟩,10), (⟨18, by decide⟩,38), (⟨17, by decide⟩,34), (⟨6, by decide⟩,5), (⟨1, by decide⟩,1), (⟨3, by decide⟩,2), (⟨11, by decide⟩,15), (⟨20, by decide⟩,47), (⟨15, by decide⟩,27), (⟨5, by decide⟩,4)]⟩,
  ⟨(57/28), [(⟨12, by decide⟩,17), (⟨7, by decide⟩,6), (⟨16, by decide⟩,30), (⟨10, by decide⟩,12), (⟨13, by decide⟩,20), (⟨18, by decide⟩,38), (⟨17, by decide⟩,34), (⟨8, by decide⟩,8), (⟨9, by decide⟩,10), (⟨2, by decide⟩,1), (⟨20, by decide⟩,47), (⟨6, by decide⟩,5), (⟨15, by decide⟩,27), (⟨11, by decide⟩,15), (⟨21, by decide⟩,52), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨4, by decide⟩,3), (⟨19, by decide⟩,43), (⟨14, by decide⟩,24)]⟩,
  ⟨(9/4), [(⟨10, by decide⟩,12), (⟨18, by decide⟩,38), (⟨17, by decide⟩,34), (⟨8, by decide⟩,8), (⟨9, by decide⟩,10), (⟨20, by decide⟩,47), (⟨2, by decide⟩,1), (⟨15, by decide⟩,27), (⟨6, by decide⟩,5), (⟨11, by decide⟩,15), (⟨21, by decide⟩,52), (⟨19, by decide⟩,43), (⟨3, by decide⟩,2), (⟨1, by decide⟩,1), (⟨5, by decide⟩,4), (⟨14, by decide⟩,24), (⟨12, by decide⟩,18), (⟨16, by decide⟩,31), (⟨4, by decide⟩,3), (⟨13, by decide⟩,21), (⟨7, by decide⟩,7)]⟩,
  ⟨(207/76), [(⟨20, by decide⟩,47), (⟨9, by decide⟩,10), (⟨8, by decide⟩,8), (⟨15, by decide⟩,27), (⟨21, by decide⟩,52), (⟨2, by decide⟩,1), (⟨11, by decide⟩,15), (⟨6, by decide⟩,5), (⟨19, by decide⟩,43), (⟨14, by decide⟩,24), (⟨16, by decide⟩,31), (⟨3, by decide⟩,2), (⟨12, by decide⟩,18), (⟨5, by decide⟩,4), (⟨1, by decide⟩,1), (⟨13, by decide⟩,21), (⟨18, by decide⟩,39), (⟨4, by decide⟩,3), (⟨10, by decide⟩,13), (⟨17, by decide⟩,35), (⟨7, by decide⟩,7)]⟩,
  ⟨(219/68), [(⟨9, by decide⟩,10), (⟨8, by decide⟩,8), (⟨21, by decide⟩,52), (⟨15, by decide⟩,27), (⟨11, by decide⟩,15), (⟨19, by decide⟩,43), (⟨2, by decide⟩,1), (⟨6, by decide⟩,5), (⟨14, by decide⟩,24), (⟨16, by decide⟩,31), (⟨12, by decide⟩,18), (⟨18, by decide⟩,39), (⟨13, by decide⟩,21), (⟨17, by decide⟩,35), (⟨3, by decide⟩,2), (⟨5, by decide⟩,4), (⟨10, by decide⟩,13), (⟨1, by decide⟩,1), (⟨7, by decide⟩,7), (⟨20, by decide⟩,48), (⟨4, by decide⟩,3)]⟩,
  ⟨(291/76), [(⟨11, by decide⟩,15), (⟨16, by decide⟩,31), (⟨14, by decide⟩,24), (⟨18, by decide⟩,39), (⟨6, by decide⟩,5), (⟨17, by decide⟩,35), (⟨12, by decide⟩,18), (⟨20, by decide⟩,48), (⟨2, by decide⟩,1), (⟨13, by decide⟩,21), (⟨10, by decide⟩,13), (⟨21, by decide⟩,53), (⟨5, by decide⟩,4), (⟨3, by decide⟩,2), (⟨7, by decide⟩,7), (⟨4, by decide⟩,3), (⟨15, by decide⟩,28), (⟨1, by decide⟩,1), (⟨9, by decide⟩,11), (⟨8, by decide⟩,9), (⟨19, by decide⟩,44)]⟩,
  ⟨(339/76), [(⟨17, by decide⟩,35), (⟨20, by decide⟩,48), (⟨12, by decide⟩,18), (⟨6, by decide⟩,5), (⟨13, by decide⟩,21), (⟨21, by decide⟩,53), (⟨2, by decide⟩,1), (⟨10, by decide⟩,13), (⟨5, by decide⟩,4), (⟨7, by decide⟩,7), (⟨15, by decide⟩,28), (⟨3, by decide⟩,2), (⟨19, by decide⟩,44), (⟨9, by decide⟩,11), (⟨4, by decide⟩,3), (⟨8, by decide⟩,9), (⟨1, by decide⟩,1), (⟨11, by decide⟩,16), (⟨16, by decide⟩,32), (⟨18, by decide⟩,40), (⟨14, by decide⟩,25)]⟩,
  ⟨(81/16), [(⟨6, by decide⟩,5), (⟨10, by decide⟩,13), (⟨2, by decide⟩,1), (⟨19, by decide⟩,44), (⟨15, by decide⟩,28), (⟨7, by decide⟩,7), (⟨5, by decide⟩,4), (⟨9, by decide⟩,11), (⟨3, by decide⟩,2), (⟨8, by decide⟩,9), (⟨4, by decide⟩,3), (⟨18, by decide⟩,40), (⟨16, by decide⟩,32), (⟨11, by decide⟩,16), (⟨1, by decide⟩,1), (⟨20, by decide⟩,49), (⟨14, by decide⟩,25), (⟨17, by decide⟩,36), (⟨21, by decide⟩,54), (⟨12, by decide⟩,19), (⟨13, by decide⟩,22)]⟩,
  ⟨(21/4), [(⟨19, by decide⟩,44), (⟨10, by decide⟩,13), (⟨15, by decide⟩,28), (⟨2, by decide⟩,1), (⟨7, by decide⟩,7), (⟨5, by decide⟩,4), (⟨9, by decide⟩,11), (⟨18, by decide⟩,40), (⟨16, by decide⟩,32), (⟨20, by decide⟩,49), (⟨8, by decide⟩,9), (⟨3, by decide⟩,2), (⟨4, by decide⟩,3), (⟨17, by decide⟩,36), (⟨11, by decide⟩,16), (⟨14, by decide⟩,25), (⟨21, by decide⟩,54), (⟨1, by decide⟩,1), (⟨12, by decide⟩,19), (⟨13, by decide⟩,22), (⟨6, by decide⟩,6)]⟩,
  ⟨(303/52), [(⟨2, by decide⟩,1), (⟨18, by decide⟩,40), (⟨20, by decide⟩,49), (⟨7, by decide⟩,7), (⟨16, by decide⟩,32), (⟨9, by decide⟩,11), (⟨5, by decide⟩,4), (⟨17, by decide⟩,36), (⟨8, by decide⟩,9), (⟨14, by decide⟩,25), (⟨21, by decide⟩,54), (⟨11, by decide⟩,16), (⟨3, by decide⟩,2), (⟨4, by decide⟩,3), (⟨13, by decide⟩,22), (⟨12, by decide⟩,19), (⟨1, by decide⟩,1), (⟨19, by decide⟩,45), (⟨6, by decide⟩,6), (⟨15, by decide⟩,29), (⟨10, by decide⟩,14)]⟩,
  ⟨(51/8), [(⟨17, by decide⟩,36), (⟨9, by decide⟩,11), (⟨14, by decide⟩,25), (⟨7, by decide⟩,7), (⟨2, by decide⟩,1), (⟨11, by decide⟩,16), (⟨5, by decide⟩,4), (⟨8, by decide⟩,9), (⟨13, by decide⟩,22), (⟨12, by decide⟩,19), (⟨3, by decide⟩,2), (⟨4, by decide⟩,3), (⟨19, by decide⟩,45), (⟨15, by decide⟩,29), (⟨1, by decide⟩,1), (⟨10, by decide⟩,14), (⟨6, by decide⟩,6), (⟨20, by decide⟩,50), (⟨18, by decide⟩,41), (⟨16, by decide⟩,33), (⟨21, by decide⟩,55)]⟩
]
private theorem ramsey22Paths9Part0_checked :
    ramseyCellCheck 33 (15/4) (15/2) (51/8) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Paths9Part0 = true := by decide +kernel

private def ramsey22Paths9Part1 : List (RamseyCell 22) := [
  ⟨(83/12), [(⟨7, by decide⟩,7), (⟨11, by decide⟩,16), (⟨8, by decide⟩,9), (⟨19, by decide⟩,45), (⟨2, by decide⟩,1), (⟨5, by decide⟩,4), (⟨13, by decide⟩,22), (⟨12, by decide⟩,19), (⟨3, by decide⟩,2), (⟨4, by decide⟩,3), (⟨15, by decide⟩,29), (⟨20, by decide⟩,50), (⟨18, by decide⟩,41), (⟨10, by decide⟩,14), (⟨21, by decide⟩,55), (⟨16, by decide⟩,33), (⟨1, by decide⟩,1), (⟨6, by decide⟩,6), (⟨17, by decide⟩,37), (⟨14, by decide⟩,26), (⟨9, by decide⟩,12)]⟩,
  ⟨(519/68), [(⟨12, by decide⟩,19), (⟨5, by decide⟩,4), (⟨2, by decide⟩,1), (⟨15, by decide⟩,29), (⟨20, by decide⟩,50), (⟨18, by decide⟩,41), (⟨21, by decide⟩,55), (⟨4, by decide⟩,3), (⟨3, by decide⟩,2), (⟨16, by decide⟩,33), (⟨17, by decide⟩,37), (⟨10, by decide⟩,14), (⟨6, by decide⟩,6), (⟨1, by decide⟩,1), (⟨14, by decide⟩,26), (⟨9, by decide⟩,12), (⟨19, by decide⟩,46), (⟨11, by decide⟩,17), (⟨7, by decide⟩,8), (⟨13, by decide⟩,23), (⟨8, by decide⟩,10)]⟩,
  ⟨(33/4), [(⟨16, by decide⟩,33), (⟨17, by decide⟩,37), (⟨2, by decide⟩,1), (⟨4, by decide⟩,3), (⟨10, by decide⟩,14), (⟨3, by decide⟩,2), (⟨14, by decide⟩,26), (⟨19, by decide⟩,46), (⟨6, by decide⟩,6), (⟨11, by decide⟩,17), (⟨9, by decide⟩,12), (⟨1, by decide⟩,1), (⟨13, by decide⟩,23), (⟨20, by decide⟩,51), (⟨12, by decide⟩,20), (⟨7, by decide⟩,8), (⟨8, by decide⟩,10), (⟨15, by decide⟩,30), (⟨21, by decide⟩,56), (⟨18, by decide⟩,42), (⟨5, by decide⟩,5)]⟩,
  ⟨(393/44), [(⟨2, by decide⟩,1), (⟨10, by decide⟩,14), (⟨4, by decide⟩,3), (⟨19, by decide⟩,46), (⟨14, by decide⟩,26), (⟨3, by decide⟩,2), (⟨6, by decide⟩,6), (⟨11, by decide⟩,17), (⟨20, by decide⟩,51), (⟨13, by decide⟩,23), (⟨9, by decide⟩,12), (⟨21, by decide⟩,56), (⟨12, by decide⟩,20), (⟨1, by decide⟩,1), (⟨18, by decide⟩,42), (⟨15, by decide⟩,30), (⟨7, by decide⟩,8), (⟨8, by decide⟩,10), (⟨17, by decide⟩,38), (⟨16, by decide⟩,34), (⟨5, by decide⟩,5)]⟩,
  ⟨(267/28), [(⟨4, by decide⟩,3), (⟨18, by decide⟩,42), (⟨3, by decide⟩,2), (⟨13, by decide⟩,23), (⟨11, by decide⟩,17), (⟨15, by decide⟩,30), (⟨6, by decide⟩,6), (⟨12, by decide⟩,20), (⟨9, by decide⟩,12), (⟨17, by decide⟩,38), (⟨16, by decide⟩,34), (⟨7, by decide⟩,8), (⟨8, by decide⟩,10), (⟨1, by decide⟩,1), (⟨19, by decide⟩,47), (⟨5, by decide⟩,5), (⟨14, by decide⟩,27), (⟨10, by decide⟩,15), (⟨20, by decide⟩,52), (⟨2, by decide⟩,2), (⟨21, by decide⟩,57)]⟩,
  ⟨(39/4), [(⟨4, by decide⟩,3), (⟨11, by decide⟩,17), (⟨15, by decide⟩,30), (⟨3, by decide⟩,2), (⟨12, by decide⟩,20), (⟨6, by decide⟩,6), (⟨9, by decide⟩,12), (⟨17, by decide⟩,38), (⟨16, by decide⟩,34), (⟨7, by decide⟩,8), (⟨8, by decide⟩,10), (⟨19, by decide⟩,47), (⟨1, by decide⟩,1), (⟨14, by decide⟩,27), (⟨5, by decide⟩,5), (⟨20, by decide⟩,52), (⟨10, by decide⟩,15), (⟨21, by decide⟩,57), (⟨18, by decide⟩,43), (⟨2, by decide⟩,2), (⟨13, by decide⟩,24)]⟩,
  ⟨(537/52), [(⟨12, by decide⟩,20), (⟨3, by decide⟩,2), (⟨17, by decide⟩,38), (⟨9, by decide⟩,12), (⟨6, by decide⟩,6), (⟨16, by decide⟩,34), (⟨19, by decide⟩,47), (⟨8, by decide⟩,10), (⟨7, by decide⟩,8), (⟨14, by decide⟩,27), (⟨1, by decide⟩,1), (⟨20, by decide⟩,52), (⟨21, by decide⟩,57), (⟨10, by decide⟩,15), (⟨5, by decide⟩,5), (⟨18, by decide⟩,43), (⟨13, by decide⟩,24), (⟨2, by decide⟩,2), (⟨15, by decide⟩,31), (⟨11, by decide⟩,18), (⟨4, by decide⟩,4)]⟩,
  ⟨(729/68), [(⟨6, by decide⟩,6), (⟨3, by decide⟩,2), (⟨8, by decide⟩,10), (⟨7, by decide⟩,8), (⟨20, by decide⟩,52), (⟨21, by decide⟩,57), (⟨14, by decide⟩,27), (⟨10, by decide⟩,15), (⟨18, by decide⟩,43), (⟨1, by decide⟩,1), (⟨5, by decide⟩,5), (⟨13, by decide⟩,24), (⟨15, by decide⟩,31), (⟨11, by decide⟩,18), (⟨17, by decide⟩,39), (⟨12, by decide⟩,21), (⟨16, by decide⟩,35), (⟨2, by decide⟩,2), (⟨4, by decide⟩,4), (⟨9, by decide⟩,13), (⟨19, by decide⟩,48)]⟩,
  ⟨(183/16), [(⟨8, by decide⟩,10), (⟨7, by decide⟩,8), (⟨18, by decide⟩,43), (⟨10, by decide⟩,15), (⟨15, by decide⟩,31), (⟨13, by decide⟩,24), (⟨17, by decide⟩,39), (⟨5, by decide⟩,5), (⟨16, by decide⟩,35), (⟨11, by decide⟩,18), (⟨19, by decide⟩,48), (⟨1, by decide⟩,1), (⟨12, by decide⟩,21), (⟨9, by decide⟩,13), (⟨20, by decide⟩,53), (⟨21, by decide⟩,58), (⟨4, by decide⟩,4), (⟨2, by decide⟩,2), (⟨6, by decide⟩,7), (⟨3, by decide⟩,3), (⟨14, by decide⟩,28)]⟩,
  ⟨(345/28), [(⟨10, by decide⟩,15), (⟨13, by decide⟩,24), (⟨19, by decide⟩,48), (⟨16, by decide⟩,35), (⟨11, by decide⟩,18), (⟨21, by decide⟩,58), (⟨12, by decide⟩,21), (⟨20, by decide⟩,53), (⟨5, by decide⟩,5), (⟨1, by decide⟩,1), (⟨9, by decide⟩,13), (⟨14, by decide⟩,28), (⟨18, by decide⟩,44), (⟨4, by decide⟩,4), (⟨6, by decide⟩,7), (⟨2, by decide⟩,2), (⟨8, by decide⟩,11), (⟨3, by decide⟩,3), (⟨7, by decide⟩,9), (⟨15, by decide⟩,32), (⟨17, by decide⟩,40)]⟩,
  ⟨(51/4), [(⟨21, by decide⟩,58), (⟨20, by decide⟩,53), (⟨11, by decide⟩,18), (⟨12, by decide⟩,21), (⟨5, by decide⟩,5), (⟨9, by decide⟩,13), (⟨18, by decide⟩,44), (⟨14, by decide⟩,28), (⟨1, by decide⟩,1), (⟨6, by decide⟩,7), (⟨4, by decide⟩,4), (⟨8, by decide⟩,11), (⟨2, by decide⟩,2), (⟨7, by decide⟩,9), (⟨17, by decide⟩,40), (⟨15, by decide⟩,32), (⟨3, by decide⟩,3), (⟨19, by decide⟩,49), (⟨10, by decide⟩,16), (⟨16, by decide⟩,36), (⟨13, by decide⟩,25)]⟩,
  ⟨(207/16), [(⟨18, by decide⟩,44), (⟨5, by decide⟩,5), (⟨14, by decide⟩,28), (⟨9, by decide⟩,13), (⟨1, by decide⟩,1), (⟨17, by decide⟩,40), (⟨6, by decide⟩,7), (⟨19, by decide⟩,49), (⟨15, by decide⟩,32), (⟨8, by decide⟩,11), (⟨4, by decide⟩,4), (⟨16, by decide⟩,36), (⟨7, by decide⟩,9), (⟨21, by decide⟩,59), (⟨13, by decide⟩,25), (⟨10, by decide⟩,16), (⟨2, by decide⟩,2), (⟨20, by decide⟩,54), (⟨3, by decide⟩,3), (⟨12, by decide⟩,22), (⟨11, by decide⟩,19)]⟩
]
private theorem ramsey22Paths9Part1_checked :
    ramseyCellCheck 33 (15/4) (15/2) (207/16) (⟨0, by decide⟩ : Fin 22) (51/8)
      ramsey22Paths9Part1 = true := by decide +kernel

private def ramsey22Paths9Part2 : List (RamseyCell 22) := [
  ⟨(591/44), [(⟨18, by decide⟩,44), (⟨14, by decide⟩,28), (⟨5, by decide⟩,5), (⟨9, by decide⟩,13), (⟨17, by decide⟩,40), (⟨19, by decide⟩,49), (⟨15, by decide⟩,32), (⟨1, by decide⟩,1), (⟨6, by decide⟩,7), (⟨8, by decide⟩,11), (⟨21, by decide⟩,59), (⟨16, by decide⟩,36), (⟨4, by decide⟩,4), (⟨20, by decide⟩,54), (⟨13, by decide⟩,25), (⟨7, by decide⟩,9), (⟨10, by decide⟩,16), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨12, by decide⟩,22), (⟨11, by decide⟩,19)]⟩,
  ⟨(111/8), [(⟨9, by decide⟩,13), (⟨5, by decide⟩,5), (⟨19, by decide⟩,49), (⟨17, by decide⟩,40), (⟨21, by decide⟩,59), (⟨15, by decide⟩,32), (⟨20, by decide⟩,54), (⟨16, by decide⟩,36), (⟨8, by decide⟩,11), (⟨6, by decide⟩,7), (⟨13, by decide⟩,25), (⟨1, by decide⟩,1), (⟨10, by decide⟩,16), (⟨4, by decide⟩,4), (⟨7, by decide⟩,9), (⟨12, by decide⟩,22), (⟨2, by decide⟩,2), (⟨11, by decide⟩,19), (⟨3, by decide⟩,3), (⟨18, by decide⟩,45), (⟨14, by decide⟩,29)]⟩,
  ⟨(173/12), [(⟨5, by decide⟩,5), (⟨16, by decide⟩,36), (⟨13, by decide⟩,25), (⟨8, by decide⟩,11), (⟨6, by decide⟩,7), (⟨10, by decide⟩,16), (⟨7, by decide⟩,9), (⟨18, by decide⟩,45), (⟨1, by decide⟩,1), (⟨4, by decide⟩,4), (⟨12, by decide⟩,22), (⟨11, by decide⟩,19), (⟨2, by decide⟩,2), (⟨3, by decide⟩,3), (⟨14, by decide⟩,29), (⟨19, by decide⟩,50), (⟨17, by decide⟩,41), (⟨21, by decide⟩,60), (⟨9, by decide⟩,14), (⟨20, by decide⟩,55), (⟨15, by decide⟩,33)]⟩,
  ⟨(1029/68), [(⟨13, by decide⟩,25), (⟨8, by decide⟩,11), (⟨18, by decide⟩,45), (⟨10, by decide⟩,16), (⟨6, by decide⟩,7), (⟨12, by decide⟩,22), (⟨7, by decide⟩,9), (⟨11, by decide⟩,19), (⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨14, by decide⟩,29), (⟨19, by decide⟩,50), (⟨21, by decide⟩,60), (⟨17, by decide⟩,41), (⟨20, by decide⟩,55), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨15, by decide⟩,33), (⟨16, by decide⟩,37), (⟨9, by decide⟩,14), (⟨5, by decide⟩,6)]⟩,
  ⟨(63/4), [(⟨12, by decide⟩,22), (⟨21, by decide⟩,60), (⟨19, by decide⟩,50), (⟨11, by decide⟩,19), (⟨6, by decide⟩,7), (⟨7, by decide⟩,9), (⟨14, by decide⟩,29), (⟨20, by decide⟩,55), (⟨17, by decide⟩,41), (⟨4, by decide⟩,4), (⟨15, by decide⟩,33), (⟨16, by decide⟩,37), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨9, by decide⟩,14), (⟨2, by decide⟩,2), (⟨13, by decide⟩,26), (⟨18, by decide⟩,46), (⟨5, by decide⟩,6), (⟨10, by decide⟩,17), (⟨8, by decide⟩,12)]⟩,
  ⟨(723/44), [(⟨17, by decide⟩,41), (⟨14, by decide⟩,29), (⟨6, by decide⟩,7), (⟨7, by decide⟩,9), (⟨16, by decide⟩,37), (⟨15, by decide⟩,33), (⟨4, by decide⟩,4), (⟨1, by decide⟩,1), (⟨9, by decide⟩,14), (⟨3, by decide⟩,3), (⟨18, by decide⟩,46), (⟨13, by decide⟩,26), (⟨2, by decide⟩,2), (⟨5, by decide⟩,6), (⟨21, by decide⟩,61), (⟨10, by decide⟩,17), (⟨19, by decide⟩,51), (⟨12, by decide⟩,23), (⟨8, by decide⟩,12), (⟨20, by decide⟩,56), (⟨11, by decide⟩,20)]⟩,
  ⟨(477/28), [(⟨18, by decide⟩,46), (⟨4, by decide⟩,4), (⟨13, by decide⟩,26), (⟨9, by decide⟩,14), (⟨21, by decide⟩,61), (⟨19, by decide⟩,51), (⟨1, by decide⟩,1), (⟨20, by decide⟩,56), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨17, by decide⟩,42), (⟨12, by decide⟩,23), (⟨10, by decide⟩,17), (⟨5, by decide⟩,6), (⟨14, by decide⟩,30), (⟨8, by decide⟩,12), (⟨11, by decide⟩,20), (⟨16, by decide⟩,38), (⟨15, by decide⟩,34), (⟨6, by decide⟩,8), (⟨7, by decide⟩,10)]⟩,
  ⟨(209/12), [(⟨13, by decide⟩,26), (⟨4, by decide⟩,4), (⟨19, by decide⟩,51), (⟨9, by decide⟩,14), (⟨20, by decide⟩,56), (⟨17, by decide⟩,42), (⟨1, by decide⟩,1), (⟨12, by decide⟩,23), (⟨3, by decide⟩,3), (⟨10, by decide⟩,17), (⟨14, by decide⟩,30), (⟨2, by decide⟩,2), (⟨11, by decide⟩,20), (⟨5, by decide⟩,6), (⟨8, by decide⟩,12), (⟨16, by decide⟩,38), (⟨15, by decide⟩,34), (⟨6, by decide⟩,8), (⟨7, by decide⟩,10), (⟨18, by decide⟩,47), (⟨21, by decide⟩,62)]⟩,
  ⟨(507/28), [(⟨4, by decide⟩,4), (⟨17, by decide⟩,42), (⟨12, by decide⟩,23), (⟨14, by decide⟩,30), (⟨10, by decide⟩,17), (⟨16, by decide⟩,38), (⟨1, by decide⟩,1), (⟨11, by decide⟩,20), (⟨3, by decide⟩,3), (⟨15, by decide⟩,34), (⟨8, by decide⟩,12), (⟨2, by decide⟩,2), (⟨5, by decide⟩,6), (⟨18, by decide⟩,47), (⟨21, by decide⟩,62), (⟨7, by decide⟩,10), (⟨6, by decide⟩,8), (⟨19, by decide⟩,52), (⟨20, by decide⟩,57), (⟨13, by decide⟩,27), (⟨9, by decide⟩,15)]⟩,
  ⟨(303/16), [(⟨11, by decide⟩,20), (⟨8, by decide⟩,12), (⟨19, by decide⟩,52), (⟨20, by decide⟩,57), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨5, by decide⟩,6), (⟨2, by decide⟩,2), (⟨13, by decide⟩,27), (⟨7, by decide⟩,10), (⟨6, by decide⟩,8), (⟨17, by decide⟩,43), (⟨9, by decide⟩,15), (⟨14, by decide⟩,31), (⟨12, by decide⟩,24), (⟨16, by decide⟩,39), (⟨4, by decide⟩,5), (⟨15, by decide⟩,35), (⟨10, by decide⟩,18), (⟨18, by decide⟩,48), (⟨21, by decide⟩,63)]⟩,
  ⟨(555/28), [(⟨8, by decide⟩,12), (⟨13, by decide⟩,27), (⟨17, by decide⟩,43), (⟨3, by decide⟩,3), (⟨5, by decide⟩,6), (⟨1, by decide⟩,1), (⟨7, by decide⟩,10), (⟨2, by decide⟩,2), (⟨6, by decide⟩,8), (⟨14, by decide⟩,31), (⟨9, by decide⟩,15), (⟨16, by decide⟩,39), (⟨21, by decide⟩,63), (⟨12, by decide⟩,24), (⟨18, by decide⟩,48), (⟨15, by decide⟩,35), (⟨10, by decide⟩,18), (⟨11, by decide⟩,21), (⟨20, by decide⟩,58), (⟨19, by decide⟩,53), (⟨4, by decide⟩,5)]⟩,
  ⟨(81/4), [(⟨5, by decide⟩,6), (⟨3, by decide⟩,3), (⟨7, by decide⟩,10), (⟨21, by decide⟩,63), (⟨16, by decide⟩,39), (⟨1, by decide⟩,1), (⟨14, by decide⟩,31), (⟨6, by decide⟩,8), (⟨18, by decide⟩,48), (⟨2, by decide⟩,2), (⟨9, by decide⟩,15), (⟨15, by decide⟩,35), (⟨12, by decide⟩,24), (⟨20, by decide⟩,58), (⟨19, by decide⟩,53), (⟨10, by decide⟩,18), (⟨11, by decide⟩,21), (⟨4, by decide⟩,5), (⟨8, by decide⟩,13), (⟨17, by decide⟩,44), (⟨13, by decide⟩,28)]⟩
]
private theorem ramsey22Paths9Part2_checked :
    ramseyCellCheck 33 (15/4) (15/2) (81/4) (⟨0, by decide⟩ : Fin 22) (207/16)
      ramsey22Paths9Part2 = true := by decide +kernel

private def ramsey22Paths9Part3 : List (RamseyCell 22) := [
  ⟨(591/28), [(⟨5, by decide⟩,6), (⟨7, by decide⟩,10), (⟨20, by decide⟩,58), (⟨15, by decide⟩,35), (⟨3, by decide⟩,3), (⟨19, by decide⟩,53), (⟨12, by decide⟩,24), (⟨6, by decide⟩,8), (⟨9, by decide⟩,15), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨11, by decide⟩,21), (⟨10, by decide⟩,18), (⟨17, by decide⟩,44), (⟨13, by decide⟩,28), (⟨4, by decide⟩,5), (⟨8, by decide⟩,13), (⟨21, by decide⟩,64), (⟨16, by decide⟩,40), (⟨18, by decide⟩,49), (⟨14, by decide⟩,32)]⟩,
  ⟨(175/8), [(⟨6, by decide⟩,8), (⟨3, by decide⟩,3), (⟨11, by decide⟩,21), (⟨17, by decide⟩,44), (⟨10, by decide⟩,18), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨21, by decide⟩,64), (⟨13, by decide⟩,28), (⟨18, by decide⟩,49), (⟨8, by decide⟩,13), (⟨16, by decide⟩,40), (⟨4, by decide⟩,5), (⟨20, by decide⟩,59), (⟨14, by decide⟩,32), (⟨19, by decide⟩,54), (⟨15, by decide⟩,36), (⟨12, by decide⟩,25), (⟨7, by decide⟩,11), (⟨5, by decide⟩,7), (⟨9, by decide⟩,16)]⟩,
  ⟨(1539/68), [(⟨13, by decide⟩,28), (⟨18, by decide⟩,49), (⟨20, by decide⟩,59), (⟨16, by decide⟩,40), (⟨19, by decide⟩,54), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨14, by decide⟩,32), (⟨15, by decide⟩,36), (⟨8, by decide⟩,13), (⟨4, by decide⟩,5), (⟨12, by decide⟩,25), (⟨17, by decide⟩,45), (⟨7, by decide⟩,11), (⟨21, by decide⟩,65), (⟨9, by decide⟩,16), (⟨5, by decide⟩,7), (⟨11, by decide⟩,22), (⟨6, by decide⟩,9), (⟨10, by decide⟩,19), (⟨3, by decide⟩,4)]⟩,
  ⟨(1203/52), [(⟨14, by decide⟩,32), (⟨15, by decide⟩,36), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨8, by decide⟩,13), (⟨12, by decide⟩,25), (⟨21, by decide⟩,65), (⟨17, by decide⟩,45), (⟨4, by decide⟩,5), (⟨9, by decide⟩,16), (⟨7, by decide⟩,11), (⟨11, by decide⟩,22), (⟨5, by decide⟩,7), (⟨10, by decide⟩,19), (⟨20, by decide⟩,60), (⟨18, by decide⟩,50), (⟨6, by decide⟩,9), (⟨13, by decide⟩,29), (⟨19, by decide⟩,55), (⟨16, by decide⟩,41), (⟨3, by decide⟩,4)]⟩,
  ⟨(1239/52), [(⟨21, by decide⟩,65), (⟨8, by decide⟩,13), (⟨2, by decide⟩,2), (⟨17, by decide⟩,45), (⟨12, by decide⟩,25), (⟨1, by decide⟩,1), (⟨4, by decide⟩,5), (⟨20, by decide⟩,60), (⟨9, by decide⟩,16), (⟨18, by decide⟩,50), (⟨11, by decide⟩,22), (⟨7, by decide⟩,11), (⟨19, by decide⟩,55), (⟨10, by decide⟩,19), (⟨16, by decide⟩,41), (⟨13, by decide⟩,29), (⟨5, by decide⟩,7), (⟨6, by decide⟩,9), (⟨15, by decide⟩,37), (⟨14, by decide⟩,33), (⟨3, by decide⟩,4)]⟩,
  ⟨(195/8), [(⟨18, by decide⟩,50), (⟨2, by decide⟩,2), (⟨19, by decide⟩,55), (⟨1, by decide⟩,1), (⟨11, by decide⟩,22), (⟨9, by decide⟩,16), (⟨16, by decide⟩,41), (⟨4, by decide⟩,5), (⟨13, by decide⟩,29), (⟨7, by decide⟩,11), (⟨10, by decide⟩,19), (⟨15, by decide⟩,37), (⟨5, by decide⟩,7), (⟨14, by decide⟩,33), (⟨6, by decide⟩,9), (⟨21, by decide⟩,66), (⟨17, by decide⟩,46), (⟨3, by decide⟩,4), (⟨12, by decide⟩,26), (⟨8, by decide⟩,14), (⟨20, by decide⟩,61)]⟩,
  ⟨(299/12), [(⟨11, by decide⟩,22), (⟨2, by decide⟩,2), (⟨9, by decide⟩,16), (⟨13, by decide⟩,29), (⟨1, by decide⟩,1), (⟨10, by decide⟩,19), (⟨21, by decide⟩,66), (⟨4, by decide⟩,5), (⟨7, by decide⟩,11), (⟨15, by decide⟩,37), (⟨14, by decide⟩,33), (⟨5, by decide⟩,7), (⟨6, by decide⟩,9), (⟨17, by decide⟩,46), (⟨20, by decide⟩,61), (⟨12, by decide⟩,26), (⟨18, by decide⟩,51), (⟨3, by decide⟩,4), (⟨8, by decide⟩,14), (⟨19, by decide⟩,56), (⟨16, by decide⟩,42)]⟩,
  ⟨(717/28), [(⟨2, by decide⟩,2), (⟨14, by decide⟩,33), (⟨7, by decide⟩,11), (⟨1, by decide⟩,1), (⟨4, by decide⟩,5), (⟨17, by decide⟩,46), (⟨20, by decide⟩,61), (⟨6, by decide⟩,9), (⟨5, by decide⟩,7), (⟨18, by decide⟩,51), (⟨19, by decide⟩,56), (⟨12, by decide⟩,26), (⟨8, by decide⟩,14), (⟨3, by decide⟩,4), (⟨16, by decide⟩,42), (⟨21, by decide⟩,67), (⟨11, by decide⟩,23), (⟨13, by decide⟩,30), (⟨9, by decide⟩,17), (⟨15, by decide⟩,38), (⟨10, by decide⟩,20)]⟩,
  ⟨(1371/52), [(⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨12, by decide⟩,26), (⟨6, by decide⟩,9), (⟨5, by decide⟩,7), (⟨16, by decide⟩,42), (⟨21, by decide⟩,67), (⟨8, by decide⟩,14), (⟨13, by decide⟩,30), (⟨11, by decide⟩,23), (⟨15, by decide⟩,38), (⟨3, by decide⟩,4), (⟨14, by decide⟩,34), (⟨9, by decide⟩,17), (⟨17, by decide⟩,47), (⟨20, by decide⟩,62), (⟨10, by decide⟩,20), (⟨7, by decide⟩,12), (⟨18, by decide⟩,52), (⟨19, by decide⟩,57), (⟨2, by decide⟩,3)]⟩,
  ⟨(1185/44), [(⟨12, by decide⟩,26), (⟨1, by decide⟩,1), (⟨6, by decide⟩,9), (⟨21, by decide⟩,67), (⟨16, by decide⟩,42), (⟨5, by decide⟩,7), (⟨8, by decide⟩,14), (⟨13, by decide⟩,30), (⟨15, by decide⟩,38), (⟨11, by decide⟩,23), (⟨14, by decide⟩,34), (⟨3, by decide⟩,4), (⟨20, by decide⟩,62), (⟨17, by decide⟩,47), (⟨9, by decide⟩,17), (⟨10, by decide⟩,20), (⟨19, by decide⟩,57), (⟨18, by decide⟩,52), (⟨7, by decide⟩,12), (⟨2, by decide⟩,3), (⟨4, by decide⟩,6)]⟩,
  ⟨(771/28), [(⟨5, by decide⟩,7), (⟨1, by decide⟩,1), (⟨15, by decide⟩,38), (⟨13, by decide⟩,30), (⟨20, by decide⟩,62), (⟨8, by decide⟩,14), (⟨17, by decide⟩,47), (⟨11, by decide⟩,23), (⟨14, by decide⟩,34), (⟨19, by decide⟩,57), (⟨9, by decide⟩,17), (⟨18, by decide⟩,52), (⟨10, by decide⟩,20), (⟨3, by decide⟩,4), (⟨21, by decide⟩,68), (⟨7, by decide⟩,12), (⟨16, by decide⟩,43), (⟨12, by decide⟩,27), (⟨4, by decide⟩,6), (⟨2, by decide⟩,3), (⟨6, by decide⟩,10)]⟩,
  ⟨(441/16), [(⟨5, by decide⟩,7), (⟨13, by decide⟩,30), (⟨1, by decide⟩,1), (⟨17, by decide⟩,47), (⟨8, by decide⟩,14), (⟨14, by decide⟩,34), (⟨11, by decide⟩,23), (⟨19, by decide⟩,57), (⟨18, by decide⟩,52), (⟨9, by decide⟩,17), (⟨10, by decide⟩,20), (⟨21, by decide⟩,68), (⟨3, by decide⟩,4), (⟨7, by decide⟩,12), (⟨16, by decide⟩,43), (⟨12, by decide⟩,27), (⟨4, by decide⟩,6), (⟨2, by decide⟩,3), (⟨6, by decide⟩,10), (⟨20, by decide⟩,63), (⟨15, by decide⟩,39)]⟩
]
private theorem ramsey22Paths9Part3_checked :
    ramseyCellCheck 33 (15/4) (15/2) (441/16) (⟨0, by decide⟩ : Fin 22) (81/4)
      ramsey22Paths9Part3 = true := by decide +kernel

private def ramsey22Paths9Part4 : List (RamseyCell 22) := [
  ⟨(111/4), [(⟨8, by decide⟩,14), (⟨11, by decide⟩,23), (⟨1, by decide⟩,1), (⟨19, by decide⟩,57), (⟨18, by decide⟩,52), (⟨9, by decide⟩,17), (⟨10, by decide⟩,20), (⟨21, by decide⟩,68), (⟨3, by decide⟩,4), (⟨16, by decide⟩,43), (⟨7, by decide⟩,12), (⟨12, by decide⟩,27), (⟨20, by decide⟩,63), (⟨4, by decide⟩,6), (⟨15, by decide⟩,39), (⟨2, by decide⟩,3), (⟨6, by decide⟩,10), (⟨13, by decide⟩,31), (⟨17, by decide⟩,48), (⟨5, by decide⟩,8), (⟨14, by decide⟩,35)]⟩,
  ⟨(797/28), [(⟨1, by decide⟩,1), (⟨10, by decide⟩,20), (⟨9, by decide⟩,17), (⟨16, by decide⟩,43), (⟨12, by decide⟩,27), (⟨3, by decide⟩,4), (⟨7, by decide⟩,12), (⟨20, by decide⟩,63), (⟨15, by decide⟩,39), (⟨17, by decide⟩,48), (⟨13, by decide⟩,31), (⟨4, by decide⟩,6), (⟨19, by decide⟩,58), (⟨6, by decide⟩,10), (⟨14, by decide⟩,35), (⟨2, by decide⟩,3), (⟨18, by decide⟩,53), (⟨11, by decide⟩,24), (⟨5, by decide⟩,8), (⟨8, by decide⟩,15), (⟨21, by decide⟩,69)]⟩,
  ⟨(465/16), [(⟨9, by decide⟩,17), (⟨1, by decide⟩,1), (⟨16, by decide⟩,43), (⟨20, by decide⟩,63), (⟨12, by decide⟩,27), (⟨7, by decide⟩,12), (⟨3, by decide⟩,4), (⟨17, by decide⟩,48), (⟨15, by decide⟩,39), (⟨19, by decide⟩,58), (⟨13, by decide⟩,31), (⟨18, by decide⟩,53), (⟨14, by decide⟩,35), (⟨6, by decide⟩,10), (⟨4, by decide⟩,6), (⟨21, by decide⟩,69), (⟨11, by decide⟩,24), (⟨8, by decide⟩,15), (⟨2, by decide⟩,3), (⟨5, by decide⟩,8), (⟨10, by decide⟩,21)]⟩,
  ⟨(1317/44), [(⟨17, by decide⟩,48), (⟨19, by decide⟩,58), (⟨15, by decide⟩,39), (⟨18, by decide⟩,53), (⟨7, by decide⟩,12), (⟨21, by decide⟩,69), (⟨13, by decide⟩,31), (⟨14, by decide⟩,35), (⟨3, by decide⟩,4), (⟨11, by decide⟩,24), (⟨6, by decide⟩,10), (⟨8, by decide⟩,15), (⟨4, by decide⟩,6), (⟨16, by decide⟩,44), (⟨5, by decide⟩,8), (⟨10, by decide⟩,21), (⟨2, by decide⟩,3), (⟨20, by decide⟩,64), (⟨9, by decide⟩,18), (⟨12, by decide⟩,28), (⟨1, by decide⟩,2)]⟩,
  ⟨(609/20), [(⟨7, by decide⟩,12), (⟨11, by decide⟩,24), (⟨3, by decide⟩,4), (⟨20, by decide⟩,64), (⟨16, by decide⟩,44), (⟨8, by decide⟩,15), (⟨6, by decide⟩,10), (⟨10, by decide⟩,21), (⟨4, by decide⟩,6), (⟨9, by decide⟩,18), (⟨5, by decide⟩,8), (⟨19, by decide⟩,59), (⟨17, by decide⟩,49), (⟨12, by decide⟩,28), (⟨2, by decide⟩,3), (⟨21, by decide⟩,70), (⟨15, by decide⟩,40), (⟨18, by decide⟩,54), (⟨13, by decide⟩,32), (⟨1, by decide⟩,2), (⟨14, by decide⟩,36)]⟩,
  ⟨(123/4), [(⟨11, by decide⟩,24), (⟨16, by decide⟩,44), (⟨3, by decide⟩,4), (⟨8, by decide⟩,15), (⟨19, by decide⟩,59), (⟨6, by decide⟩,10), (⟨10, by decide⟩,21), (⟨17, by decide⟩,49), (⟨21, by decide⟩,70), (⟨9, by decide⟩,18), (⟨18, by decide⟩,54), (⟨4, by decide⟩,6), (⟨12, by decide⟩,28), (⟨15, by decide⟩,40), (⟨5, by decide⟩,8), (⟨2, by decide⟩,3), (⟨13, by decide⟩,32), (⟨14, by decide⟩,36), (⟨7, by decide⟩,13), (⟨20, by decide⟩,65), (⟨1, by decide⟩,2)]⟩,
  ⟨(1629/52), [(⟨3, by decide⟩,4), (⟨19, by decide⟩,59), (⟨8, by decide⟩,15), (⟨21, by decide⟩,70), (⟨17, by decide⟩,49), (⟨10, by decide⟩,21), (⟨6, by decide⟩,10), (⟨18, by decide⟩,54), (⟨9, by decide⟩,18), (⟨15, by decide⟩,40), (⟨12, by decide⟩,28), (⟨4, by decide⟩,6), (⟨5, by decide⟩,8), (⟨14, by decide⟩,36), (⟨13, by decide⟩,32), (⟨2, by decide⟩,3), (⟨20, by decide⟩,65), (⟨7, by decide⟩,13), (⟨1, by decide⟩,2), (⟨16, by decide⟩,45), (⟨11, by decide⟩,25)]⟩,
  ⟨(255/8), [(⟨10, by decide⟩,21), (⟨15, by decide⟩,40), (⟨8, by decide⟩,15), (⟨3, by decide⟩,4), (⟨12, by decide⟩,28), (⟨6, by decide⟩,10), (⟨9, by decide⟩,18), (⟨14, by decide⟩,36), (⟨13, by decide⟩,32), (⟨4, by decide⟩,6), (⟨5, by decide⟩,8), (⟨20, by decide⟩,65), (⟨16, by decide⟩,45), (⟨2, by decide⟩,3), (⟨11, by decide⟩,25), (⟨7, by decide⟩,13), (⟨21, by decide⟩,71), (⟨19, by decide⟩,60), (⟨17, by decide⟩,50), (⟨18, by decide⟩,55), (⟨1, by decide⟩,2)]⟩,
  ⟨(389/12), [(⟨9, by decide⟩,18), (⟨20, by decide⟩,65), (⟨3, by decide⟩,4), (⟨6, by decide⟩,10), (⟨14, by decide⟩,36), (⟨13, by decide⟩,32), (⟨4, by decide⟩,6), (⟨5, by decide⟩,8), (⟨16, by decide⟩,45), (⟨21, by decide⟩,71), (⟨19, by decide⟩,60), (⟨11, by decide⟩,25), (⟨17, by decide⟩,50), (⟨2, by decide⟩,3), (⟨7, by decide⟩,13), (⟨18, by decide⟩,55), (⟨15, by decide⟩,41), (⟨10, by decide⟩,22), (⟨1, by decide⟩,2), (⟨8, by decide⟩,16), (⟨12, by decide⟩,29)]⟩,
  ⟨33, [(⟨3, by decide⟩,4), (⟨16, by decide⟩,45), (⟨21, by decide⟩,71), (⟨19, by decide⟩,60), (⟨5, by decide⟩,8), (⟨4, by decide⟩,6), (⟨17, by decide⟩,50), (⟨18, by decide⟩,55), (⟨11, by decide⟩,25), (⟨7, by decide⟩,13), (⟨2, by decide⟩,3), (⟨15, by decide⟩,41), (⟨10, by decide⟩,22), (⟨20, by decide⟩,66), (⟨12, by decide⟩,29), (⟨8, by decide⟩,16), (⟨14, by decide⟩,37), (⟨9, by decide⟩,19), (⟨1, by decide⟩,2), (⟨13, by decide⟩,33), (⟨6, by decide⟩,11)]⟩
]
private theorem ramsey22Paths9Part4_checked :
    ramseyCellCheck 33 (15/4) (15/2) 33 (⟨0, by decide⟩ : Fin 22) (441/16)
      ramsey22Paths9Part4 = true := by decide +kernel

private def ramsey22Join9Part0 := ramsey22Paths9Part0 ++ ramsey22Paths9Part1
private theorem ramsey22Join9Part0_checked :
    ramseyCellCheck 33 (15/4) (15/2) (207/16) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join9Part0 = true := ramseyCellCheck_append ramsey22Paths9Part0_checked ramsey22Paths9Part1_checked

private def ramsey22Join9Part1 := ramsey22Paths9Part2 ++ ramsey22Paths9Part3
private theorem ramsey22Join9Part1_checked :
    ramseyCellCheck 33 (15/4) (15/2) (441/16) (⟨0, by decide⟩ : Fin 22) (207/16)
      ramsey22Join9Part1 = true := ramseyCellCheck_append ramsey22Paths9Part2_checked ramsey22Paths9Part3_checked

private def ramsey22Join9Part2 := ramsey22Join9Part0 ++ ramsey22Join9Part1
private theorem ramsey22Join9Part2_checked :
    ramseyCellCheck 33 (15/4) (15/2) (441/16) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join9Part2 = true := ramseyCellCheck_append ramsey22Join9Part0_checked ramsey22Join9Part1_checked

private def ramsey22Join9Part3 := ramsey22Join9Part2 ++ ramsey22Paths9Part4
private theorem ramsey22Join9Part3_checked :
    ramseyCellCheck 33 (15/4) (15/2) 33 (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join9Part3 = true := ramseyCellCheck_append ramsey22Join9Part2_checked ramsey22Paths9Part4_checked

private theorem ramsey22Row9 : ramseyMaxGap 33 22 (15/4) = (15/2) := by
  apply le_antisymm
  · have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramsey22Join9Part3_checked
    have h := ramseyBound_of_numericCover 33 (15/4) (15/2) 22 (by norm_num)
      (by decide) (by norm_num) hcover
    norm_num at h
    exact h
  · apply ramsey22Witness (p := 33) (q := (15/4)) (beta := (123/4))
      (left := (45/2)) (right := 30) <;> try norm_num
    intro k
    fin_cases k
    · exact ⟨0, by norm_num [ramseyLiftValue]⟩
    · exact ⟨2, by norm_num [ramseyLiftValue]⟩
    · exact ⟨3, by norm_num [ramseyLiftValue]⟩
    · exact ⟨4, by norm_num [ramseyLiftValue]⟩
    · exact ⟨6, by norm_num [ramseyLiftValue]⟩
    · exact ⟨8, by norm_num [ramseyLiftValue]⟩
    · exact ⟨10, by norm_num [ramseyLiftValue]⟩
    · exact ⟨13, by norm_num [ramseyLiftValue]⟩
    · exact ⟨15, by norm_num [ramseyLiftValue]⟩
    · exact ⟨18, by norm_num [ramseyLiftValue]⟩
    · exact ⟨21, by norm_num [ramseyLiftValue]⟩
    · exact ⟨24, by norm_num [ramseyLiftValue]⟩
    · exact ⟨28, by norm_num [ramseyLiftValue]⟩
    · exact ⟨32, by norm_num [ramseyLiftValue]⟩
    · exact ⟨36, by norm_num [ramseyLiftValue]⟩
    · exact ⟨40, by norm_num [ramseyLiftValue]⟩
    · exact ⟨44, by norm_num [ramseyLiftValue]⟩
    · exact ⟨49, by norm_num [ramseyLiftValue]⟩
    · exact ⟨54, by norm_num [ramseyLiftValue]⟩
    · exact ⟨59, by norm_num [ramseyLiftValue]⟩
    · exact ⟨65, by norm_num [ramseyLiftValue]⟩
    · exact ⟨70, by norm_num [ramseyLiftValue]⟩

private def ramsey22Paths10Part0 : List (RamseyCell 22) := [
  ⟨(45/76), [(⟨21, by decide⟩,77), (⟨20, by decide⟩,70), (⟨4, by decide⟩,3), (⟨16, by decide⟩,45), (⟨2, by decide⟩,1), (⟨3, by decide⟩,2), (⟨7, by decide⟩,9), (⟨18, by decide⟩,57), (⟨13, by decide⟩,30), (⟨10, by decide⟩,18), (⟨17, by decide⟩,51), (⟨5, by decide⟩,5), (⟨6, by decide⟩,7), (⟨15, by decide⟩,40), (⟨14, by decide⟩,35), (⟨8, by decide⟩,12), (⟨1, by decide⟩,1), (⟨9, by decide⟩,15), (⟨12, by decide⟩,26), (⟨11, by decide⟩,22), (⟨19, by decide⟩,64)]⟩,
  ⟨(5/4), [(⟨18, by decide⟩,57), (⟨4, by decide⟩,3), (⟨17, by decide⟩,51), (⟨13, by decide⟩,30), (⟨2, by decide⟩,1), (⟨7, by decide⟩,9), (⟨10, by decide⟩,18), (⟨3, by decide⟩,2), (⟨15, by decide⟩,40), (⟨14, by decide⟩,35), (⟨5, by decide⟩,5), (⟨6, by decide⟩,7), (⟨12, by decide⟩,26), (⟨19, by decide⟩,64), (⟨21, by decide⟩,78), (⟨11, by decide⟩,22), (⟨8, by decide⟩,12), (⟨9, by decide⟩,15), (⟨1, by decide⟩,1), (⟨20, by decide⟩,71), (⟨16, by decide⟩,46)]⟩,
  ⟨(127/68), [(⟨4, by decide⟩,3), (⟨10, by decide⟩,18), (⟨15, by decide⟩,40), (⟨7, by decide⟩,9), (⟨2, by decide⟩,1), (⟨14, by decide⟩,35), (⟨21, by decide⟩,78), (⟨19, by decide⟩,64), (⟨3, by decide⟩,2), (⟨12, by decide⟩,26), (⟨5, by decide⟩,5), (⟨11, by decide⟩,22), (⟨20, by decide⟩,71), (⟨6, by decide⟩,7), (⟨9, by decide⟩,15), (⟨8, by decide⟩,12), (⟨16, by decide⟩,46), (⟨18, by decide⟩,58), (⟨1, by decide⟩,1), (⟨17, by decide⟩,52), (⟨13, by decide⟩,31)]⟩,
  ⟨(8/3), [(⟨20, by decide⟩,71), (⟨7, by decide⟩,9), (⟨12, by decide⟩,26), (⟨2, by decide⟩,1), (⟨11, by decide⟩,22), (⟨3, by decide⟩,2), (⟨9, by decide⟩,15), (⟨5, by decide⟩,5), (⟨8, by decide⟩,12), (⟨6, by decide⟩,7), (⟨16, by decide⟩,46), (⟨18, by decide⟩,58), (⟨17, by decide⟩,52), (⟨13, by decide⟩,31), (⟨1, by decide⟩,1), (⟨21, by decide⟩,79), (⟨15, by decide⟩,41), (⟨19, by decide⟩,65), (⟨10, by decide⟩,19), (⟨14, by decide⟩,36), (⟨4, by decide⟩,4)]⟩,
  ⟨(153/44), [(⟨18, by decide⟩,58), (⟨16, by decide⟩,46), (⟨9, by decide⟩,15), (⟨2, by decide⟩,1), (⟨8, by decide⟩,12), (⟨3, by decide⟩,2), (⟨17, by decide⟩,52), (⟨6, by decide⟩,7), (⟨5, by decide⟩,5), (⟨21, by decide⟩,79), (⟨13, by decide⟩,31), (⟨19, by decide⟩,65), (⟨15, by decide⟩,41), (⟨20, by decide⟩,72), (⟨14, by decide⟩,36), (⟨10, by decide⟩,19), (⟨1, by decide⟩,1), (⟨7, by decide⟩,10), (⟨4, by decide⟩,4), (⟨12, by decide⟩,27), (⟨11, by decide⟩,23)]⟩,
  ⟨(213/52), [(⟨19, by decide⟩,65), (⟨6, by decide⟩,7), (⟨2, by decide⟩,1), (⟨5, by decide⟩,5), (⟨3, by decide⟩,2), (⟨13, by decide⟩,31), (⟨20, by decide⟩,72), (⟨15, by decide⟩,41), (⟨14, by decide⟩,36), (⟨10, by decide⟩,19), (⟨18, by decide⟩,59), (⟨12, by decide⟩,27), (⟨16, by decide⟩,47), (⟨7, by decide⟩,10), (⟨1, by decide⟩,1), (⟨11, by decide⟩,23), (⟨4, by decide⟩,4), (⟨17, by decide⟩,53), (⟨21, by decide⟩,80), (⟨9, by decide⟩,16), (⟨8, by decide⟩,13)]⟩,
  ⟨(14/3), [(⟨5, by decide⟩,5), (⟨2, by decide⟩,1), (⟨3, by decide⟩,2), (⟨14, by decide⟩,36), (⟨18, by decide⟩,59), (⟨10, by decide⟩,19), (⟨16, by decide⟩,47), (⟨12, by decide⟩,27), (⟨17, by decide⟩,53), (⟨21, by decide⟩,80), (⟨11, by decide⟩,23), (⟨7, by decide⟩,10), (⟨1, by decide⟩,1), (⟨4, by decide⟩,4), (⟨19, by decide⟩,66), (⟨9, by decide⟩,16), (⟨20, by decide⟩,73), (⟨8, by decide⟩,13), (⟨15, by decide⟩,42), (⟨13, by decide⟩,32), (⟨6, by decide⟩,8)]⟩,
  ⟨(275/52), [(⟨2, by decide⟩,1), (⟨10, by decide⟩,19), (⟨17, by decide⟩,53), (⟨12, by decide⟩,27), (⟨19, by decide⟩,66), (⟨11, by decide⟩,23), (⟨20, by decide⟩,73), (⟨7, by decide⟩,10), (⟨9, by decide⟩,16), (⟨15, by decide⟩,42), (⟨13, by decide⟩,32), (⟨4, by decide⟩,4), (⟨8, by decide⟩,13), (⟨1, by decide⟩,1), (⟨14, by decide⟩,37), (⟨6, by decide⟩,8), (⟨18, by decide⟩,60), (⟨5, by decide⟩,6), (⟨3, by decide⟩,3), (⟨16, by decide⟩,48), (⟨21, by decide⟩,81)]⟩,
  ⟨(37/6), [(⟨11, by decide⟩,23), (⟨15, by decide⟩,42), (⟨7, by decide⟩,10), (⟨13, by decide⟩,32), (⟨9, by decide⟩,16), (⟨14, by decide⟩,37), (⟨18, by decide⟩,60), (⟨8, by decide⟩,13), (⟨4, by decide⟩,4), (⟨21, by decide⟩,81), (⟨16, by decide⟩,48), (⟨1, by decide⟩,1), (⟨6, by decide⟩,8), (⟨17, by decide⟩,54), (⟨5, by decide⟩,6), (⟨19, by decide⟩,67), (⟨12, by decide⟩,28), (⟨20, by decide⟩,74), (⟨10, by decide⟩,20), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2)]⟩,
  ⟨(55/8), [(⟨13, by decide⟩,32), (⟨18, by decide⟩,60), (⟨21, by decide⟩,81), (⟨7, by decide⟩,10), (⟨14, by decide⟩,37), (⟨9, by decide⟩,16), (⟨16, by decide⟩,48), (⟨8, by decide⟩,13), (⟨17, by decide⟩,54), (⟨19, by decide⟩,67), (⟨20, by decide⟩,74), (⟨4, by decide⟩,4), (⟨6, by decide⟩,8), (⟨12, by decide⟩,28), (⟨1, by decide⟩,1), (⟨10, by decide⟩,20), (⟨5, by decide⟩,6), (⟨11, by decide⟩,24), (⟨3, by decide⟩,3), (⟨15, by decide⟩,43), (⟨2, by decide⟩,2)]⟩,
  ⟨(523/68), [(⟨8, by decide⟩,13), (⟨12, by decide⟩,28), (⟨4, by decide⟩,4), (⟨10, by decide⟩,20), (⟨6, by decide⟩,8), (⟨15, by decide⟩,43), (⟨11, by decide⟩,24), (⟨21, by decide⟩,82), (⟨5, by decide⟩,6), (⟨18, by decide⟩,61), (⟨1, by decide⟩,1), (⟨13, by decide⟩,33), (⟨14, by decide⟩,38), (⟨3, by decide⟩,3), (⟨2, by decide⟩,2), (⟨16, by decide⟩,49), (⟨20, by decide⟩,75), (⟨17, by decide⟩,55), (⟨9, by decide⟩,17), (⟨19, by decide⟩,68), (⟨7, by decide⟩,11)]⟩,
  ⟨(67/8), [(⟨12, by decide⟩,28), (⟨21, by decide⟩,82), (⟨10, by decide⟩,20), (⟨15, by decide⟩,43), (⟨18, by decide⟩,61), (⟨4, by decide⟩,4), (⟨11, by decide⟩,24), (⟨6, by decide⟩,8), (⟨13, by decide⟩,33), (⟨5, by decide⟩,6), (⟨14, by decide⟩,38), (⟨20, by decide⟩,75), (⟨19, by decide⟩,68), (⟨16, by decide⟩,49), (⟨17, by decide⟩,55), (⟨1, by decide⟩,1), (⟨3, by decide⟩,3), (⟨9, by decide⟩,17), (⟨7, by decide⟩,11), (⟨2, by decide⟩,2), (⟨8, by decide⟩,14)]⟩
]
private theorem ramsey22Paths10Part0_checked :
    ramseyCellCheck 33 (23/4) 8 (67/8) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Paths10Part0 = true := by decide +kernel

private def ramsey22Paths10Part1 : List (RamseyCell 22) := [
  ⟨(395/44), [(⟨11, by decide⟩,24), (⟨20, by decide⟩,75), (⟨6, by decide⟩,8), (⟨4, by decide⟩,4), (⟨19, by decide⟩,68), (⟨13, by decide⟩,33), (⟨14, by decide⟩,38), (⟨17, by decide⟩,55), (⟨16, by decide⟩,49), (⟨5, by decide⟩,6), (⟨9, by decide⟩,17), (⟨1, by decide⟩,1), (⟨7, by decide⟩,11), (⟨3, by decide⟩,3), (⟨21, by decide⟩,83), (⟨8, by decide⟩,14), (⟨2, by decide⟩,2), (⟨12, by decide⟩,29), (⟨18, by decide⟩,62), (⟨15, by decide⟩,44), (⟨10, by decide⟩,21)]⟩,
  ⟨(135/14), [(⟨6, by decide⟩,8), (⟨4, by decide⟩,4), (⟨5, by decide⟩,6), (⟨21, by decide⟩,83), (⟨9, by decide⟩,17), (⟨18, by decide⟩,62), (⟨7, by decide⟩,11), (⟨12, by decide⟩,29), (⟨1, by decide⟩,1), (⟨15, by decide⟩,44), (⟨3, by decide⟩,3), (⟨8, by decide⟩,14), (⟨20, by decide⟩,76), (⟨19, by decide⟩,69), (⟨2, by decide⟩,2), (⟨10, by decide⟩,21), (⟨11, by decide⟩,25), (⟨17, by decide⟩,56), (⟨16, by decide⟩,50), (⟨13, by decide⟩,34), (⟨14, by decide⟩,39)]⟩,
  ⟨(39/4), [(⟨4, by decide⟩,4), (⟨21, by decide⟩,83), (⟨5, by decide⟩,6), (⟨9, by decide⟩,17), (⟨18, by decide⟩,62), (⟨7, by decide⟩,11), (⟨12, by decide⟩,29), (⟨15, by decide⟩,44), (⟨1, by decide⟩,1), (⟨20, by decide⟩,76), (⟨8, by decide⟩,14), (⟨3, by decide⟩,3), (⟨19, by decide⟩,69), (⟨10, by decide⟩,21), (⟨2, by decide⟩,2), (⟨17, by decide⟩,56), (⟨11, by decide⟩,25), (⟨16, by decide⟩,50), (⟨13, by decide⟩,34), (⟨14, by decide⟩,39), (⟨6, by decide⟩,9)]⟩,
  ⟨(805/76), [(⟨5, by decide⟩,6), (⟨9, by decide⟩,17), (⟨20, by decide⟩,76), (⟨15, by decide⟩,44), (⟨12, by decide⟩,29), (⟨19, by decide⟩,69), (⟨7, by decide⟩,11), (⟨8, by decide⟩,14), (⟨17, by decide⟩,56), (⟨16, by decide⟩,50), (⟨10, by decide⟩,21), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨11, by decide⟩,25), (⟨14, by decide⟩,39), (⟨13, by decide⟩,34), (⟨21, by decide⟩,84), (⟨2, by decide⟩,2), (⟨6, by decide⟩,9), (⟨4, by decide⟩,5), (⟨18, by decide⟩,63)]⟩,
  ⟨(45/4), [(⟨5, by decide⟩,6), (⟨17, by decide⟩,56), (⟨16, by decide⟩,50), (⟨7, by decide⟩,11), (⟨8, by decide⟩,14), (⟨14, by decide⟩,39), (⟨21, by decide⟩,84), (⟨13, by decide⟩,34), (⟨10, by decide⟩,21), (⟨11, by decide⟩,25), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨18, by decide⟩,63), (⟨20, by decide⟩,77), (⟨6, by decide⟩,9), (⟨19, by decide⟩,70), (⟨15, by decide⟩,45), (⟨4, by decide⟩,5), (⟨9, by decide⟩,18), (⟨12, by decide⟩,30)]⟩,
  ⟨(625/52), [(⟨8, by decide⟩,14), (⟨11, by decide⟩,25), (⟨10, by decide⟩,21), (⟨18, by decide⟩,63), (⟨20, by decide⟩,77), (⟨19, by decide⟩,70), (⟨3, by decide⟩,3), (⟨1, by decide⟩,1), (⟨15, by decide⟩,45), (⟨2, by decide⟩,2), (⟨6, by decide⟩,9), (⟨17, by decide⟩,57), (⟨12, by decide⟩,30), (⟨9, by decide⟩,18), (⟨21, by decide⟩,85), (⟨16, by decide⟩,51), (⟨4, by decide⟩,5), (⟨5, by decide⟩,7), (⟨14, by decide⟩,40), (⟨13, by decide⟩,35), (⟨7, by decide⟩,12)]⟩,
  ⟨(51/4), [(⟨19, by decide⟩,70), (⟨15, by decide⟩,45), (⟨17, by decide⟩,57), (⟨3, by decide⟩,3), (⟨21, by decide⟩,85), (⟨16, by decide⟩,51), (⟨12, by decide⟩,30), (⟨1, by decide⟩,1), (⟨6, by decide⟩,9), (⟨9, by decide⟩,18), (⟨2, by decide⟩,2), (⟨14, by decide⟩,40), (⟨13, by decide⟩,35), (⟨4, by decide⟩,5), (⟨5, by decide⟩,7), (⟨11, by decide⟩,26), (⟨18, by decide⟩,64), (⟨10, by decide⟩,22), (⟨7, by decide⟩,12), (⟨20, by decide⟩,78), (⟨8, by decide⟩,15)]⟩,
  ⟨(909/68), [(⟨16, by decide⟩,51), (⟨12, by decide⟩,30), (⟨3, by decide⟩,3), (⟨9, by decide⟩,18), (⟨14, by decide⟩,40), (⟨6, by decide⟩,9), (⟨1, by decide⟩,1), (⟨13, by decide⟩,35), (⟨20, by decide⟩,78), (⟨18, by decide⟩,64), (⟨2, by decide⟩,2), (⟨11, by decide⟩,26), (⟨4, by decide⟩,5), (⟨10, by decide⟩,22), (⟨19, by decide⟩,71), (⟨5, by decide⟩,7), (⟨8, by decide⟩,15), (⟨7, by decide⟩,12), (⟨15, by decide⟩,46), (⟨21, by decide⟩,86), (⟨17, by decide⟩,58)]⟩,
  ⟨(733/52), [(⟨20, by decide⟩,78), (⟨14, by decide⟩,40), (⟨18, by decide⟩,64), (⟨9, by decide⟩,18), (⟨3, by decide⟩,3), (⟨13, by decide⟩,35), (⟨6, by decide⟩,9), (⟨19, by decide⟩,71), (⟨11, by decide⟩,26), (⟨1, by decide⟩,1), (⟨10, by decide⟩,22), (⟨2, by decide⟩,2), (⟨21, by decide⟩,86), (⟨8, by decide⟩,15), (⟨4, by decide⟩,5), (⟨7, by decide⟩,12), (⟨5, by decide⟩,7), (⟨15, by decide⟩,46), (⟨17, by decide⟩,58), (⟨16, by decide⟩,52), (⟨12, by decide⟩,31)]⟩,
  ⟨(205/14), [(⟨9, by decide⟩,18), (⟨3, by decide⟩,3), (⟨6, by decide⟩,9), (⟨21, by decide⟩,86), (⟨11, by decide⟩,26), (⟨10, by decide⟩,22), (⟨17, by decide⟩,58), (⟨15, by decide⟩,46), (⟨1, by decide⟩,1), (⟨8, by decide⟩,15), (⟨2, by decide⟩,2), (⟨7, by decide⟩,12), (⟨4, by decide⟩,5), (⟨5, by decide⟩,7), (⟨16, by decide⟩,52), (⟨20, by decide⟩,79), (⟨12, by decide⟩,31), (⟨18, by decide⟩,65), (⟨14, by decide⟩,41), (⟨19, by decide⟩,72), (⟨13, by decide⟩,36)]⟩,
  ⟨(811/52), [(⟨10, by decide⟩,22), (⟨3, by decide⟩,3), (⟨16, by decide⟩,52), (⟨20, by decide⟩,79), (⟨8, by decide⟩,15), (⟨7, by decide⟩,12), (⟨18, by decide⟩,65), (⟨5, by decide⟩,7), (⟨1, by decide⟩,1), (⟨4, by decide⟩,5), (⟨2, by decide⟩,2), (⟨12, by decide⟩,31), (⟨19, by decide⟩,72), (⟨14, by decide⟩,41), (⟨21, by decide⟩,87), (⟨13, by decide⟩,36), (⟨9, by decide⟩,19), (⟨17, by decide⟩,59), (⟨11, by decide⟩,27), (⟨15, by decide⟩,47), (⟨6, by decide⟩,10)]⟩,
  ⟨(97/6), [(⟨3, by decide⟩,3), (⟨18, by decide⟩,65), (⟨8, by decide⟩,15), (⟨19, by decide⟩,72), (⟨7, by decide⟩,12), (⟨14, by decide⟩,41), (⟨21, by decide⟩,87), (⟨12, by decide⟩,31), (⟨5, by decide⟩,7), (⟨4, by decide⟩,5), (⟨1, by decide⟩,1), (⟨2, by decide⟩,2), (⟨13, by decide⟩,36), (⟨17, by decide⟩,59), (⟨9, by decide⟩,19), (⟨15, by decide⟩,47), (⟨11, by decide⟩,27), (⟨16, by decide⟩,53), (⟨20, by decide⟩,80), (⟨10, by decide⟩,23), (⟨6, by decide⟩,10)]⟩
]
private theorem ramsey22Paths10Part1_checked :
    ramseyCellCheck 33 (23/4) 8 (97/6) (⟨0, by decide⟩ : Fin 22) (67/8)
      ramsey22Paths10Part1 = true := by decide +kernel

private def ramsey22Paths10Part2 : List (RamseyCell 22) := [
  ⟨(1013/60), [(⟨13, by decide⟩,36), (⟨5, by decide⟩,7), (⟨17, by decide⟩,59), (⟨4, by decide⟩,5), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨15, by decide⟩,47), (⟨20, by decide⟩,80), (⟨9, by decide⟩,19), (⟨16, by decide⟩,53), (⟨11, by decide⟩,27), (⟨10, by decide⟩,23), (⟨18, by decide⟩,66), (⟨19, by decide⟩,73), (⟨21, by decide⟩,88), (⟨6, by decide⟩,10), (⟨8, by decide⟩,16), (⟨14, by decide⟩,42), (⟨3, by decide⟩,4), (⟨12, by decide⟩,32), (⟨7, by decide⟩,13)]⟩,
  ⟨(1061/60), [(⟨16, by decide⟩,53), (⟨5, by decide⟩,7), (⟨4, by decide⟩,5), (⟨18, by decide⟩,66), (⟨19, by decide⟩,73), (⟨11, by decide⟩,27), (⟨21, by decide⟩,88), (⟨9, by decide⟩,19), (⟨2, by decide⟩,2), (⟨1, by decide⟩,1), (⟨10, by decide⟩,23), (⟨14, by decide⟩,42), (⟨6, by decide⟩,10), (⟨12, by decide⟩,32), (⟨8, by decide⟩,16), (⟨17, by decide⟩,60), (⟨13, by decide⟩,37), (⟨7, by decide⟩,13), (⟨20, by decide⟩,81), (⟨3, by decide⟩,4), (⟨15, by decide⟩,48)]⟩,
  ⟨(147/8), [(⟨4, by decide⟩,5), (⟨10, by decide⟩,23), (⟨2, by decide⟩,2), (⟨14, by decide⟩,42), (⟨1, by decide⟩,1), (⟨12, by decide⟩,32), (⟨17, by decide⟩,60), (⟨20, by decide⟩,81), (⟨6, by decide⟩,10), (⟨13, by decide⟩,37), (⟨8, by decide⟩,16), (⟨15, by decide⟩,48), (⟨7, by decide⟩,13), (⟨16, by decide⟩,54), (⟨21, by decide⟩,89), (⟨18, by decide⟩,67), (⟨19, by decide⟩,74), (⟨3, by decide⟩,4), (⟨5, by decide⟩,8), (⟨11, by decide⟩,28), (⟨9, by decide⟩,20)]⟩,
  ⟨(835/44), [(⟨17, by decide⟩,60), (⟨12, by decide⟩,32), (⟨2, by decide⟩,2), (⟨13, by decide⟩,37), (⟨21, by decide⟩,89), (⟨1, by decide⟩,1), (⟨15, by decide⟩,48), (⟨8, by decide⟩,16), (⟨16, by decide⟩,54), (⟨6, by decide⟩,10), (⟨19, by decide⟩,74), (⟨18, by decide⟩,67), (⟨7, by decide⟩,13), (⟨11, by decide⟩,28), (⟨3, by decide⟩,4), (⟨9, by decide⟩,20), (⟨5, by decide⟩,8), (⟨10, by decide⟩,24), (⟨14, by decide⟩,43), (⟨4, by decide⟩,6), (⟨20, by decide⟩,82)]⟩,
  ⟨(275/14), [(⟨19, by decide⟩,74), (⟨18, by decide⟩,67), (⟨15, by decide⟩,48), (⟨16, by decide⟩,54), (⟨2, by decide⟩,2), (⟨8, by decide⟩,16), (⟨6, by decide⟩,10), (⟨1, by decide⟩,1), (⟨7, by decide⟩,13), (⟨11, by decide⟩,28), (⟨20, by decide⟩,82), (⟨9, by decide⟩,20), (⟨14, by decide⟩,43), (⟨3, by decide⟩,4), (⟨17, by decide⟩,61), (⟨5, by decide⟩,8), (⟨10, by decide⟩,24), (⟨4, by decide⟩,6), (⟨21, by decide⟩,90), (⟨12, by decide⟩,33), (⟨13, by decide⟩,38)]⟩,
  ⟨(81/4), [(⟨8, by decide⟩,16), (⟨2, by decide⟩,2), (⟨6, by decide⟩,10), (⟨1, by decide⟩,1), (⟨7, by decide⟩,13), (⟨20, by decide⟩,82), (⟨11, by decide⟩,28), (⟨17, by decide⟩,61), (⟨14, by decide⟩,43), (⟨9, by decide⟩,20), (⟨21, by decide⟩,90), (⟨10, by decide⟩,24), (⟨3, by decide⟩,4), (⟨5, by decide⟩,8), (⟨19, by decide⟩,75), (⟨12, by decide⟩,33), (⟨18, by decide⟩,68), (⟨13, by decide⟩,38), (⟨16, by decide⟩,55), (⟨15, by decide⟩,49), (⟨4, by decide⟩,6)]⟩,
  ⟨(207/10), [(⟨6, by decide⟩,10), (⟨2, by decide⟩,2), (⟨11, by decide⟩,28), (⟨7, by decide⟩,13), (⟨17, by decide⟩,61), (⟨21, by decide⟩,90), (⟨1, by decide⟩,1), (⟨14, by decide⟩,43), (⟨9, by decide⟩,20), (⟨19, by decide⟩,75), (⟨10, by decide⟩,24), (⟨18, by decide⟩,68), (⟨12, by decide⟩,33), (⟨16, by decide⟩,55), (⟨13, by decide⟩,38), (⟨15, by decide⟩,49), (⟨5, by decide⟩,8), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6), (⟨8, by decide⟩,17), (⟨20, by decide⟩,83)]⟩,
  ⟨(85/4), [(⟨2, by decide⟩,2), (⟨18, by decide⟩,68), (⟨9, by decide⟩,20), (⟨1, by decide⟩,1), (⟨16, by decide⟩,55), (⟨10, by decide⟩,24), (⟨15, by decide⟩,49), (⟨12, by decide⟩,33), (⟨13, by decide⟩,38), (⟨5, by decide⟩,8), (⟨3, by decide⟩,4), (⟨20, by decide⟩,83), (⟨4, by decide⟩,6), (⟨8, by decide⟩,17), (⟨21, by decide⟩,91), (⟨17, by decide⟩,62), (⟨6, by decide⟩,11), (⟨11, by decide⟩,29), (⟨14, by decide⟩,44), (⟨19, by decide⟩,76), (⟨7, by decide⟩,14)]⟩,
  ⟨(395/18), [(⟨10, by decide⟩,24), (⟨13, by decide⟩,38), (⟨12, by decide⟩,33), (⟨20, by decide⟩,83), (⟨1, by decide⟩,1), (⟨5, by decide⟩,8), (⟨21, by decide⟩,91), (⟨3, by decide⟩,4), (⟨17, by decide⟩,62), (⟨4, by decide⟩,6), (⟨8, by decide⟩,17), (⟨19, by decide⟩,76), (⟨14, by decide⟩,44), (⟨11, by decide⟩,29), (⟨18, by decide⟩,69), (⟨6, by decide⟩,11), (⟨7, by decide⟩,14), (⟨16, by decide⟩,56), (⟨15, by decide⟩,50), (⟨9, by decide⟩,21), (⟨2, by decide⟩,3)]⟩,
  ⟨(1901/84), [(⟨1, by decide⟩,1), (⟨17, by decide⟩,62), (⟨5, by decide⟩,8), (⟨19, by decide⟩,76), (⟨18, by decide⟩,69), (⟨14, by decide⟩,44), (⟨3, by decide⟩,4), (⟨8, by decide⟩,17), (⟨11, by decide⟩,29), (⟨4, by decide⟩,6), (⟨16, by decide⟩,56), (⟨15, by decide⟩,50), (⟨6, by decide⟩,11), (⟨7, by decide⟩,14), (⟨13, by decide⟩,39), (⟨20, by decide⟩,84), (⟨12, by decide⟩,34), (⟨9, by decide⟩,21), (⟨10, by decide⟩,25), (⟨2, by decide⟩,3), (⟨21, by decide⟩,92)]⟩,
  ⟨(91/4), [(⟨17, by decide⟩,62), (⟨1, by decide⟩,1), (⟨19, by decide⟩,76), (⟨5, by decide⟩,8), (⟨18, by decide⟩,69), (⟨14, by decide⟩,44), (⟨3, by decide⟩,4), (⟨8, by decide⟩,17), (⟨11, by decide⟩,29), (⟨4, by decide⟩,6), (⟨16, by decide⟩,56), (⟨15, by decide⟩,50), (⟨6, by decide⟩,11), (⟨7, by decide⟩,14), (⟨13, by decide⟩,39), (⟨20, by decide⟩,84), (⟨12, by decide⟩,34), (⟨9, by decide⟩,21), (⟨10, by decide⟩,25), (⟨21, by decide⟩,92), (⟨2, by decide⟩,3)]⟩,
  ⟨(1223/52), [(⟨14, by decide⟩,44), (⟨1, by decide⟩,1), (⟨5, by decide⟩,8), (⟨16, by decide⟩,56), (⟨11, by decide⟩,29), (⟨8, by decide⟩,17), (⟨20, by decide⟩,84), (⟨15, by decide⟩,50), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6), (⟨21, by decide⟩,92), (⟨13, by decide⟩,39), (⟨12, by decide⟩,34), (⟨6, by decide⟩,11), (⟨7, by decide⟩,14), (⟨10, by decide⟩,25), (⟨9, by decide⟩,21), (⟨17, by decide⟩,63), (⟨19, by decide⟩,77), (⟨18, by decide⟩,70), (⟨2, by decide⟩,3)]⟩
]
private theorem ramsey22Paths10Part2_checked :
    ramseyCellCheck 33 (23/4) 8 (1223/52) (⟨0, by decide⟩ : Fin 22) (97/6)
      ramsey22Paths10Part2 = true := by decide +kernel

private def ramsey22Paths10Part3 : List (RamseyCell 22) := [
  ⟨24, [(⟨11, by decide⟩,29), (⟨15, by decide⟩,50), (⟨5, by decide⟩,8), (⟨1, by decide⟩,1), (⟨8, by decide⟩,17), (⟨21, by decide⟩,92), (⟨13, by decide⟩,39), (⟨3, by decide⟩,4), (⟨12, by decide⟩,34), (⟨4, by decide⟩,6), (⟨10, by decide⟩,25), (⟨6, by decide⟩,11), (⟨9, by decide⟩,21), (⟨7, by decide⟩,14), (⟨17, by decide⟩,63), (⟨19, by decide⟩,77), (⟨18, by decide⟩,70), (⟨14, by decide⟩,45), (⟨2, by decide⟩,3), (⟨16, by decide⟩,57), (⟨20, by decide⟩,85)]⟩,
  ⟨(97/4), [(⟨5, by decide⟩,8), (⟨8, by decide⟩,17), (⟨1, by decide⟩,1), (⟨13, by decide⟩,39), (⟨12, by decide⟩,34), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6), (⟨17, by decide⟩,63), (⟨10, by decide⟩,25), (⟨19, by decide⟩,77), (⟨9, by decide⟩,21), (⟨6, by decide⟩,11), (⟨7, by decide⟩,14), (⟨18, by decide⟩,70), (⟨14, by decide⟩,45), (⟨16, by decide⟩,57), (⟨20, by decide⟩,85), (⟨2, by decide⟩,3), (⟨15, by decide⟩,51), (⟨21, by decide⟩,93), (⟨11, by decide⟩,30)]⟩,
  ⟨(199/8), [(⟨12, by decide⟩,34), (⟨17, by decide⟩,63), (⟨1, by decide⟩,1), (⟨10, by decide⟩,25), (⟨18, by decide⟩,70), (⟨3, by decide⟩,4), (⟨9, by decide⟩,21), (⟨4, by decide⟩,6), (⟨7, by decide⟩,14), (⟨6, by decide⟩,11), (⟨14, by decide⟩,45), (⟨20, by decide⟩,85), (⟨16, by decide⟩,57), (⟨21, by decide⟩,93), (⟨15, by decide⟩,51), (⟨11, by decide⟩,30), (⟨2, by decide⟩,3), (⟨13, by decide⟩,40), (⟨8, by decide⟩,18), (⟨5, by decide⟩,9), (⟨19, by decide⟩,78)]⟩,
  ⟨(1331/52), [(⟨9, by decide⟩,21), (⟨1, by decide⟩,1), (⟨20, by decide⟩,85), (⟨7, by decide⟩,14), (⟨3, by decide⟩,4), (⟨6, by decide⟩,11), (⟨4, by decide⟩,6), (⟨14, by decide⟩,45), (⟨21, by decide⟩,93), (⟨16, by decide⟩,57), (⟨15, by decide⟩,51), (⟨11, by decide⟩,30), (⟨19, by decide⟩,78), (⟨13, by decide⟩,40), (⟨17, by decide⟩,64), (⟨8, by decide⟩,18), (⟨2, by decide⟩,3), (⟨12, by decide⟩,35), (⟨5, by decide⟩,9), (⟨18, by decide⟩,71), (⟨10, by decide⟩,26)]⟩,
  ⟨(183/7), [(⟨7, by decide⟩,14), (⟨1, by decide⟩,1), (⟨6, by decide⟩,11), (⟨3, by decide⟩,4), (⟨4, by decide⟩,6), (⟨15, by decide⟩,51), (⟨19, by decide⟩,78), (⟨11, by decide⟩,30), (⟨17, by decide⟩,64), (⟨13, by decide⟩,40), (⟨18, by decide⟩,71), (⟨12, by decide⟩,35), (⟨8, by decide⟩,18), (⟨2, by decide⟩,3), (⟨5, by decide⟩,9), (⟨20, by decide⟩,86), (⟨10, by decide⟩,26), (⟨21, by decide⟩,94), (⟨9, by decide⟩,22), (⟨16, by decide⟩,58), (⟨14, by decide⟩,46)]⟩,
  ⟨(1409/52), [(⟨3, by decide⟩,4), (⟨18, by decide⟩,71), (⟨1, by decide⟩,1), (⟨11, by decide⟩,30), (⟨13, by decide⟩,40), (⟨20, by decide⟩,86), (⟨21, by decide⟩,94), (⟨12, by decide⟩,35), (⟨8, by decide⟩,18), (⟨16, by decide⟩,58), (⟨10, by decide⟩,26), (⟨14, by decide⟩,46), (⟨5, by decide⟩,9), (⟨9, by decide⟩,22), (⟨2, by decide⟩,3), (⟨15, by decide⟩,52), (⟨19, by decide⟩,79), (⟨7, by decide⟩,15), (⟨6, by decide⟩,12), (⟨17, by decide⟩,65), (⟨4, by decide⟩,7)]⟩,
  ⟨(83/3), [(⟨1, by decide⟩,1), (⟨12, by decide⟩,35), (⟨16, by decide⟩,58), (⟨8, by decide⟩,18), (⟨14, by decide⟩,46), (⟨10, by decide⟩,26), (⟨15, by decide⟩,52), (⟨19, by decide⟩,79), (⟨9, by decide⟩,22), (⟨5, by decide⟩,9), (⟨17, by decide⟩,65), (⟨2, by decide⟩,3), (⟨7, by decide⟩,15), (⟨18, by decide⟩,72), (⟨6, by decide⟩,12), (⟨20, by decide⟩,87), (⟨13, by decide⟩,41), (⟨21, by decide⟩,95), (⟨11, by decide⟩,31), (⟨4, by decide⟩,7), (⟨3, by decide⟩,5)]⟩,
  ⟨(227/8), [(⟨8, by decide⟩,18), (⟨15, by decide⟩,52), (⟨10, by decide⟩,26), (⟨17, by decide⟩,65), (⟨9, by decide⟩,22), (⟨18, by decide⟩,72), (⟨20, by decide⟩,87), (⟨21, by decide⟩,95), (⟨5, by decide⟩,9), (⟨7, by decide⟩,15), (⟨13, by decide⟩,41), (⟨11, by decide⟩,31), (⟨2, by decide⟩,3), (⟨6, by decide⟩,12), (⟨12, by decide⟩,36), (⟨4, by decide⟩,7), (⟨16, by decide⟩,59), (⟨3, by decide⟩,5), (⟨1, by decide⟩,2), (⟨14, by decide⟩,47), (⟨19, by decide⟩,80)]⟩,
  ⟨(1985/68), [(⟨9, by decide⟩,22), (⟨13, by decide⟩,41), (⟨5, by decide⟩,9), (⟨11, by decide⟩,31), (⟨7, by decide⟩,15), (⟨16, by decide⟩,59), (⟨12, by decide⟩,36), (⟨6, by decide⟩,12), (⟨19, by decide⟩,80), (⟨2, by decide⟩,3), (⟨14, by decide⟩,47), (⟨15, by decide⟩,53), (⟨4, by decide⟩,7), (⟨3, by decide⟩,5), (⟨17, by decide⟩,66), (⟨21, by decide⟩,96), (⟨18, by decide⟩,73), (⟨10, by decide⟩,27), (⟨20, by decide⟩,88), (⟨8, by decide⟩,19), (⟨1, by decide⟩,2)]⟩,
  ⟨(239/8), [(⟨11, by decide⟩,31), (⟨16, by decide⟩,59), (⟨19, by decide⟩,80), (⟨5, by decide⟩,9), (⟨12, by decide⟩,36), (⟨7, by decide⟩,15), (⟨14, by decide⟩,47), (⟨6, by decide⟩,12), (⟨15, by decide⟩,53), (⟨21, by decide⟩,96), (⟨20, by decide⟩,88), (⟨17, by decide⟩,66), (⟨18, by decide⟩,73), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7), (⟨10, by decide⟩,27), (⟨8, by decide⟩,19), (⟨3, by decide⟩,5), (⟨9, by decide⟩,23), (⟨1, by decide⟩,2), (⟨13, by decide⟩,42)]⟩,
  ⟨(1341/44), [(⟨14, by decide⟩,47), (⟨7, by decide⟩,15), (⟨15, by decide⟩,53), (⟨5, by decide⟩,9), (⟨18, by decide⟩,73), (⟨17, by decide⟩,66), (⟨6, by decide⟩,12), (⟨10, by decide⟩,27), (⟨2, by decide⟩,3), (⟨8, by decide⟩,19), (⟨4, by decide⟩,7), (⟨9, by decide⟩,23), (⟨13, by decide⟩,42), (⟨3, by decide⟩,5), (⟨19, by decide⟩,81), (⟨16, by decide⟩,60), (⟨11, by decide⟩,32), (⟨1, by decide⟩,2), (⟨12, by decide⟩,37), (⟨21, by decide⟩,97), (⟨20, by decide⟩,89)]⟩,
  ⟨(218/7), [(⟨6, by decide⟩,12), (⟨10, by decide⟩,27), (⟨19, by decide⟩,81), (⟨8, by decide⟩,19), (⟨13, by decide⟩,42), (⟨2, by decide⟩,3), (⟨16, by decide⟩,60), (⟨4, by decide⟩,7), (⟨9, by decide⟩,23), (⟨21, by decide⟩,97), (⟨20, by decide⟩,89), (⟨3, by decide⟩,5), (⟨11, by decide⟩,32), (⟨12, by decide⟩,37), (⟨18, by decide⟩,74), (⟨17, by decide⟩,67), (⟨14, by decide⟩,48), (⟨15, by decide⟩,54), (⟨1, by decide⟩,2), (⟨7, by decide⟩,16), (⟨5, by decide⟩,10)]⟩
]
private theorem ramsey22Paths10Part3_checked :
    ramseyCellCheck 33 (23/4) 8 (218/7) (⟨0, by decide⟩ : Fin 22) (1223/52)
      ramsey22Paths10Part3 = true := by decide +kernel

private def ramsey22Paths10Part4 : List (RamseyCell 22) := [
  ⟨(125/4), [(⟨6, by decide⟩,12), (⟨10, by decide⟩,27), (⟨19, by decide⟩,81), (⟨8, by decide⟩,19), (⟨13, by decide⟩,42), (⟨16, by decide⟩,60), (⟨2, by decide⟩,3), (⟨21, by decide⟩,97), (⟨9, by decide⟩,23), (⟨4, by decide⟩,7), (⟨20, by decide⟩,89), (⟨11, by decide⟩,32), (⟨3, by decide⟩,5), (⟨18, by decide⟩,74), (⟨12, by decide⟩,37), (⟨17, by decide⟩,67), (⟨14, by decide⟩,48), (⟨15, by decide⟩,54), (⟨7, by decide⟩,16), (⟨1, by decide⟩,2), (⟨5, by decide⟩,10)]⟩,
  ⟨(1407/44), [(⟨6, by decide⟩,12), (⟨19, by decide⟩,81), (⟨10, by decide⟩,27), (⟨16, by decide⟩,60), (⟨21, by decide⟩,97), (⟨13, by decide⟩,42), (⟨8, by decide⟩,19), (⟨20, by decide⟩,89), (⟨9, by decide⟩,23), (⟨2, by decide⟩,3), (⟨4, by decide⟩,7), (⟨18, by decide⟩,74), (⟨11, by decide⟩,32), (⟨17, by decide⟩,67), (⟨12, by decide⟩,37), (⟨15, by decide⟩,54), (⟨14, by decide⟩,48), (⟨3, by decide⟩,5), (⟨7, by decide⟩,16), (⟨1, by decide⟩,2), (⟨5, by decide⟩,10)]⟩,
  ⟨(587/18), [(⟨17, by decide⟩,67), (⟨8, by decide⟩,19), (⟨9, by decide⟩,23), (⟨15, by decide⟩,54), (⟨14, by decide⟩,48), (⟨11, by decide⟩,32), (⟨12, by decide⟩,37), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨19, by decide⟩,82), (⟨7, by decide⟩,16), (⟨21, by decide⟩,98), (⟨20, by decide⟩,90), (⟨16, by decide⟩,61), (⟨5, by decide⟩,10), (⟨10, by decide⟩,28), (⟨13, by decide⟩,43), (⟨1, by decide⟩,2), (⟨6, by decide⟩,13), (⟨18, by decide⟩,75)]⟩,
  ⟨(131/4), [(⟨8, by decide⟩,19), (⟨9, by decide⟩,23), (⟨15, by decide⟩,54), (⟨14, by decide⟩,48), (⟨11, by decide⟩,32), (⟨12, by decide⟩,37), (⟨4, by decide⟩,7), (⟨2, by decide⟩,3), (⟨3, by decide⟩,5), (⟨19, by decide⟩,82), (⟨21, by decide⟩,98), (⟨7, by decide⟩,16), (⟨20, by decide⟩,90), (⟨16, by decide⟩,61), (⟨5, by decide⟩,10), (⟨10, by decide⟩,28), (⟨13, by decide⟩,43), (⟨1, by decide⟩,2), (⟨6, by decide⟩,13), (⟨18, by decide⟩,75), (⟨17, by decide⟩,68)]⟩,
  ⟨33, [(⟨19, by decide⟩,82), (⟨4, by decide⟩,7), (⟨21, by decide⟩,98), (⟨2, by decide⟩,3), (⟨20, by decide⟩,90), (⟨3, by decide⟩,5), (⟨16, by decide⟩,61), (⟨7, by decide⟩,16), (⟨13, by decide⟩,43), (⟨10, by decide⟩,28), (⟨18, by decide⟩,75), (⟨5, by decide⟩,10), (⟨17, by decide⟩,68), (⟨6, by decide⟩,13), (⟨1, by decide⟩,2), (⟨15, by decide⟩,55), (⟨8, by decide⟩,20), (⟨14, by decide⟩,49), (⟨9, by decide⟩,24), (⟨12, by decide⟩,38), (⟨11, by decide⟩,33)]⟩
]
private theorem ramsey22Paths10Part4_checked :
    ramseyCellCheck 33 (23/4) 8 33 (⟨0, by decide⟩ : Fin 22) (218/7)
      ramsey22Paths10Part4 = true := by decide +kernel

private def ramsey22Join10Part0 := ramsey22Paths10Part0 ++ ramsey22Paths10Part1
private theorem ramsey22Join10Part0_checked :
    ramseyCellCheck 33 (23/4) 8 (97/6) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join10Part0 = true := ramseyCellCheck_append ramsey22Paths10Part0_checked ramsey22Paths10Part1_checked

private def ramsey22Join10Part1 := ramsey22Paths10Part2 ++ ramsey22Paths10Part3
private theorem ramsey22Join10Part1_checked :
    ramseyCellCheck 33 (23/4) 8 (218/7) (⟨0, by decide⟩ : Fin 22) (97/6)
      ramsey22Join10Part1 = true := ramseyCellCheck_append ramsey22Paths10Part2_checked ramsey22Paths10Part3_checked

private def ramsey22Join10Part2 := ramsey22Join10Part0 ++ ramsey22Join10Part1
private theorem ramsey22Join10Part2_checked :
    ramseyCellCheck 33 (23/4) 8 (218/7) (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join10Part2 = true := ramseyCellCheck_append ramsey22Join10Part0_checked ramsey22Join10Part1_checked

private def ramsey22Join10Part3 := ramsey22Join10Part2 ++ ramsey22Paths10Part4
private theorem ramsey22Join10Part3_checked :
    ramseyCellCheck 33 (23/4) 8 33 (⟨0, by decide⟩ : Fin 22) 0
      ramsey22Join10Part3 = true := ramseyCellCheck_append ramsey22Join10Part2_checked ramsey22Paths10Part4_checked

private theorem ramsey22Row10 : ramseyMaxGap 33 22 (23/4) = 8 := by
  apply le_antisymm
  · have hcover := ramseyLiftCover_of_cells (by decide) (⟨0, by decide⟩ : Fin 22) rfl ramsey22Join10Part3_checked
    have h := ramseyBound_of_numericCover 33 (23/4) 8 22 (by norm_num)
      (by decide) (by norm_num) hcover
    norm_num at h
    exact h
  · apply ramsey22Witness (p := 33) (q := (23/4)) (beta := (131/4))
      (left := 0) (right := 8) <;> try norm_num
    intro k
    fin_cases k
    · exact ⟨0, by norm_num [ramseyLiftValue]⟩
    · exact ⟨2, by norm_num [ramseyLiftValue]⟩
    · exact ⟨3, by norm_num [ramseyLiftValue]⟩
    · exact ⟨5, by norm_num [ramseyLiftValue]⟩
    · exact ⟨7, by norm_num [ramseyLiftValue]⟩
    · exact ⟨10, by norm_num [ramseyLiftValue]⟩
    · exact ⟨13, by norm_num [ramseyLiftValue]⟩
    · exact ⟨16, by norm_num [ramseyLiftValue]⟩
    · exact ⟨20, by norm_num [ramseyLiftValue]⟩
    · exact ⟨24, by norm_num [ramseyLiftValue]⟩
    · exact ⟨28, by norm_num [ramseyLiftValue]⟩
    · exact ⟨32, by norm_num [ramseyLiftValue]⟩
    · exact ⟨37, by norm_num [ramseyLiftValue]⟩
    · exact ⟨43, by norm_num [ramseyLiftValue]⟩
    · exact ⟨49, by norm_num [ramseyLiftValue]⟩
    · exact ⟨55, by norm_num [ramseyLiftValue]⟩
    · exact ⟨61, by norm_num [ramseyLiftValue]⟩
    · exact ⟨68, by norm_num [ramseyLiftValue]⟩
    · exact ⟨75, by norm_num [ramseyLiftValue]⟩
    · exact ⟨82, by norm_num [ramseyLiftValue]⟩
    · exact ⟨90, by norm_num [ramseyLiftValue]⟩
    · exact ⟨98, by norm_num [ramseyLiftValue]⟩

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ramseyTwentyTwoPairs_checked⟩
  intro p s u gap h
  simp only [ramseyTwentyTwoGapData, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ramsey22Row0
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ramsey22Row1
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ramsey22Row2
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ramsey22Row3
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ramsey22Row4
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ramsey22Row5
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ramsey22Row6
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ramsey22Row7
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ramsey22Row8
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ramsey22Row9
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    exact ramsey22Row10
