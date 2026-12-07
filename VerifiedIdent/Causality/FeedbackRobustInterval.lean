import VerifiedIdent.Causality.TwoStageFeedbackSharpness

namespace VerifiedIdent.Causality.TwoStageFeedback

/-- Varying both responder probabilities in their ranges fills the whole overlap interval. -/
private theorem realize_overlap {pl pu ql qu r : ℝ}
    (hp : pl ≤ pu) (hpu : pu ≤ 1) (hq : ql ≤ qu) (hqu : qu ≤ 1)
    (hlo : max 0 (pl + ql - 1) ≤ r) (hhi : r ≤ min pu qu) :
    ∃ p ∈ Set.Icc pl pu, ∃ q ∈ Set.Icc ql qu, r ∈ Set.Icc (max 0 (p + q - 1)) (min p q) := by
  obtain ⟨hr₀, hr⟩ := max_le_iff.mp hlo
  obtain ⟨hrp, hrq⟩ := le_min_iff.mp hhi
  refine ⟨max pl r, ⟨le_max_left .., max_le hp hrp⟩,
    max ql r, ⟨le_max_left .., max_le hq hrq⟩,
    max_le hr₀ ?_, le_min (le_max_right ..) (le_max_right ..)⟩
  rcases max_cases pl r with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases max_cases ql r with ⟨k, _⟩ | ⟨k, _⟩ <;> rw [h, k] <;> linarith

/-- Exact observed-gap envelope when the structural overlap can move by at most ε.
The input ranges are the feasible ranges after intersection with the unit interval. -/
theorem robust_interval_iff {pl pu ql qu ε d : ℝ}
    (hpl : 0 ≤ pl) (hp : pl ≤ pu) (hpu : pu ≤ 1)
    (hql : 0 ≤ ql) (hq : ql ≤ qu) (hqu : qu ≤ 1) (hε : 0 ≤ ε) :
    (∃ p ∈ Set.Icc pl pu, ∃ q ∈ Set.Icc ql qu,
      ∃ r ∈ Set.Icc (max 0 (p + q - 1)) (min p q),
        d ∈ Set.Icc (-1 : ℝ) 1 ∧ |d - r| ≤ ε) ↔
    d ∈ Set.Icc (max (-1) (max 0 (pl + ql - 1) - ε)) (min 1 (min pu qu + ε)) := by
  let L := max 0 (pl + ql - 1)
  let U := min pu qu
  change _ ↔ max (-1) (L - ε) ≤ d ∧ d ≤ min 1 (U + ε)
  constructor
  · rintro ⟨p, ⟨hpl', hpu'⟩, q, ⟨hql', hqu'⟩, r, ⟨hrlo, hrhi⟩, ⟨hdlo, hdhi⟩, he⟩
    have hL : L ≤ r := (max_le_max_left 0 (by linarith : pl + ql - 1 ≤ p + q - 1)).trans hrlo
    have hU : r ≤ U := hrhi.trans (min_le_min hpu' hqu')
    obtain ⟨h₁, h₂⟩ := abs_le.mp he
    exact ⟨max_le hdlo (by linarith), le_min hdhi (by linarith)⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨hdlo, hLd⟩ := max_le_iff.mp hlo
    obtain ⟨hdhi, hdU⟩ := le_min_iff.mp hhi
    have hLU : L ≤ U := max_le (le_min (hpl.trans hp) (hql.trans hq))
      (le_min (by linarith) (by linarith))
    let r := max L (min U d)
    have hL : L ≤ r := le_max_left ..
    have hU : r ≤ U := max_le hLU (min_le_left ..)
    have hrd : r ≤ d + ε := max_le (by linarith) ((min_le_right U d).trans (by linarith))
    have hdr : d - ε ≤ r := (le_min (by linarith : d - ε ≤ U) (by linarith : d - ε ≤ d)).trans
      (le_max_right ..)
    obtain ⟨p, hp', q, hq', hr⟩ := realize_overlap hp hpu hq hqu hL hU
    exact ⟨p, hp', q, hq', r, hr, ⟨hdlo, hdhi⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The envelope is realizable by two monotone stages with zero false-arm rates on a common law. -/
theorem robust_interval_realizable_iff {pl pu ql qu ε d : ℝ}
    (hpl : 0 ≤ pl) (hp : pl ≤ pu) (hpu : pu ≤ 1)
    (hql : 0 ≤ ql) (hq : ql ≤ qu) (hqu : qu ≤ 1) (hε : 0 ≤ ε) :
    (∃ law : Law TrialBits, ∃ f g : TrialBits → Bool → Bool,
      ResponseMonotone f ∧ ResponseMonotone g ∧
      armRate law f false = 0 ∧ armRate law g false = 0 ∧
      armRate law f true ∈ Set.Icc pl pu ∧ armRate law g true ∈ Set.Icc ql qu ∧
      d ∈ Set.Icc (-1 : ℝ) 1 ∧ |d - riskGap law (composeStages f g)| ≤ ε) ↔
    d ∈ Set.Icc (max (-1) (max 0 (pl + ql - 1) - ε)) (min 1 (min pu qu + ε)) := by
  rw [← robust_interval_iff hpl hp hpu hql hq hqu hε]
  constructor
  · rintro ⟨law, f, g, hm, hn, hf, hg, hp', hq', hd, he⟩
    have bounds := riskGap_bounds law f g hm hn
    have hf' : riskGap law f = armRate law f true := by simp [riskGap, hf]
    have hg' : riskGap law g = armRate law g true := by simp [riskGap, hg]
    rw [hf', hg'] at bounds
    exact ⟨_, hp', _, hq', _, bounds, hd, he⟩
  · rintro ⟨p, hp', q, hq', r, hr, hd, he⟩
    obtain ⟨law, f, g, hm, hn, hf₀, hf₁, hg₀, hg₁, hfg⟩ :=
      exists_exact_arm_rates 0 p 0 q r le_rfl (hpl.trans hp'.1) (hp'.2.trans hpu)
        le_rfl (hql.trans hq'.1) (hq'.2.trans hqu) (by simpa using hr.1) (by simpa using hr.2)
    exact ⟨law, f, g, hm, hn, hf₀, hg₀, hf₁ ▸ hp', hg₁ ▸ hq', hd, hfg ▸ he⟩

end VerifiedIdent.Causality.TwoStageFeedback
