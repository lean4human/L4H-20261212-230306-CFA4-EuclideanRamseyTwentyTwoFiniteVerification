import Mathlib

noncomputable def ramseyResidue (p x : ℝ) : ℝ := x - (⌊x/p⌋ : ℝ) * p

noncomputable def ramseyCircleGap (p : ℝ) (m : ℕ) (u β : ℝ) : ℝ := by
  classical
  let xs := ((Finset.range m).image fun k =>
    ramseyResidue p (-u*(k : ℝ)^2-β*k)).sort (· ≤ ·)
  let adjacent := (xs.zip xs.tail).map (fun pair => pair.2-pair.1)
  exact (adjacent ++ [p + xs.headD 0 - xs.getLastD 0]).foldl max 0

noncomputable def ramseyMaxGap (p : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  sSup (Set.range fun β : ℝ => ramseyCircleGap p m u β)

noncomputable def ramseyTwentyTwoGapData : List (ℕ × ℕ × ℝ × ℝ) :=
  [(17,4,1,4),(17,4,2,4),(17,4,1/2,4),(17,4,2/3,133/39),(17,4,3/5,39/10),
   (29,6,7,6),(29,6,14,17/3),(29,6,1/4,23/4),(29,6,157/11,731/132),
   (33,8,15/4,15/2),(33,8,23/4,8)]

def ramseyRationalCovered (a b p s : ℕ) (lo hi : ℝ) : Prop :=
  let T := (p : ℝ)/2
  ⌈((b : ℝ)*lo-(a : ℝ)*(T-(s : ℝ)))/T⌉ ≤ ⌊((b : ℝ)*hi-(a : ℝ)*s)/T⌋

def ramseyTwentyTwoRemainingPairs : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 5) ×ˢ (Finset.Icc 1 57)).filter
    (fun q => q.1.Coprime q.2 ∧ 25*q.1+14*q.2 < 825)

def ramseyTwentyTwoFiniteVerification : Prop := by
  classical
  let checked := ramseyTwentyTwoRemainingPairs.filter
    (fun q => ramseyRationalCovered q.1 q.2 33 8 (9/25) (16/25))
  exact (∀ (p s : ℕ) (u gap : ℝ), (p,s,u,gap) ∈ ramseyTwentyTwoGapData →
      ramseyMaxGap p 22 u = gap) ∧
    ramseyTwentyTwoRemainingPairs.card = 187 ∧ checked.card = 104 ∧
    (∀ q ∈ ramseyTwentyTwoRemainingPairs \ checked,
      ∃ (p s : ℕ) (u gap : ℝ), (p,s,u,gap) ∈ ramseyTwentyTwoGapData ∧
        let δ := ((s : ℝ)-gap)/110
        ramseyRationalCovered q.1 q.2 p s (u-δ) (u+δ))

def wishpool_target_prop : Prop :=
  ramseyTwentyTwoFiniteVerification
