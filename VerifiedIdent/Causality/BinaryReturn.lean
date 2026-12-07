import VerifiedIdent.Branching.ObservationLaw

namespace VerifiedIdent.Causality

open VerifiedIdent.Branching VerifiedIdent.Entropy

abbrev BinaryLaw := Distribution (Finset.univ : Finset Bool)

/-- The distribution on Booleans with the specified mass at true. -/
noncomputable def binaryDistribution (p : ℝ) (nonnegative : 0 ≤ p) (atMostOne : p ≤ 1) : BinaryLaw where
  mass outcome := if outcome then p else 1 - p
  nonnegative outcome _ := by
    cases outcome
    · exact sub_nonneg.mpr atMostOne
    · exact nonnegative
  normalized := by
    simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
    ring

theorem binary_law_false_mass (law : BinaryLaw) : law.mass false = 1 - law.mass true := by
  have total := law.normalized
  rw [Fintype.sum_bool] at total
  linarith

theorem binary_law_eq_iff_true_mass (first second : BinaryLaw) :
    first = second ↔ first.mass true = second.mass true := by
  constructor
  · intro same
    rw [same]
  · intro same
    apply distribution_eq_of_mass
    funext outcome
    cases outcome
    · rw [binary_law_false_mass first, binary_law_false_mass second, same]
    · exact same

theorem binary_return_true_mass (prior : BinaryLaw) (channel : Bool → BinaryLaw) :
    (mixture prior channel).mass true = (channel false).mass true +
      ((channel true).mass true - (channel false).mass true) * prior.mass true := by
  simp only [mixture, Fintype.sum_bool, binary_law_false_mass prior]
  ring

theorem binary_return_true_mass_sub (first second : BinaryLaw) (channel : Bool → BinaryLaw) :
    (mixture first channel).mass true - (mixture second channel).mass true =
      ((channel true).mass true - (channel false).mass true) * (first.mass true - second.mass true) := by
  rw [binary_return_true_mass, binary_return_true_mass]
  ring

theorem binary_return_eq_iff (first second : BinaryLaw) (channel : Bool → BinaryLaw) :
    mixture first channel = mixture second channel ↔
      (channel false).mass true = (channel true).mass true ∨ first = second := by
  rw [binary_law_eq_iff_true_mass (mixture first channel) (mixture second channel),
    ← sub_eq_zero, binary_return_true_mass_sub, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    binary_law_eq_iff_true_mass first second]
  exact or_congr eq_comm Iff.rfl

theorem binary_return_injective_iff (channel : Bool → BinaryLaw) :
    Function.Injective (fun prior : BinaryLaw => mixture prior channel) ↔
      (channel false).mass true ≠ (channel true).mass true := by
  constructor
  · intro injective coincident
    let first := binaryDistribution 0 (by norm_num) (by norm_num)
    let second := binaryDistribution 1 (by norm_num) (by norm_num)
    have returns := (binary_return_eq_iff first second channel).mpr (Or.inl coincident)
    have impossible := (binary_law_eq_iff_true_mass first second).mp (injective returns)
    change (0 : ℝ) = 1 at impossible
    norm_num at impossible
  · intro separates first second returns
    exact ((binary_return_eq_iff first second channel).mp returns).resolve_left separates

theorem binary_return_decode_true_mass (prior : BinaryLaw) (channel : Bool → BinaryLaw)
    (separates : (channel false).mass true ≠ (channel true).mass true) :
    ((mixture prior channel).mass true - (channel false).mass true) /
      ((channel true).mass true - (channel false).mass true) = prior.mass true := by
  apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm separates))).mpr
  rw [binary_return_true_mass]
  ring

theorem binary_return_distance (first second : BinaryLaw) (channel : Bool → BinaryLaw) :
    |(mixture first channel).mass true - (mixture second channel).mass true| =
      |(channel true).mass true - (channel false).mass true| * |first.mass true - second.mass true| := by
  rw [binary_return_true_mass_sub, abs_mul]

end VerifiedIdent.Causality
