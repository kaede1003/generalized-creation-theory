import VerifiedIdent.Causality.BinaryReturn

namespace VerifiedIdent.Examples.BinaryReturn

open VerifiedIdent.Causality VerifiedIdent.Entropy

noncomputable def quarterLaw : BinaryLaw := binaryDistribution (1 / 4) (by norm_num) (by norm_num)

noncomputable def threeQuarterLaw : BinaryLaw := binaryDistribution (3 / 4) (by norm_num) (by norm_num)

noncomputable def noisyChannel : Bool → BinaryLaw
  | false => quarterLaw
  | true => threeQuarterLaw

theorem noisy_channel_separates : (noisyChannel false).mass true ≠ (noisyChannel true).mass true := by
  change (1 / 4 : ℝ) ≠ 3 / 4
  norm_num

theorem quarter_returns_three_eighths : (mixture quarterLaw noisyChannel).mass true = 3 / 8 := by
  rw [binary_return_true_mass]
  change (1 / 4 : ℝ) + (3 / 4 - 1 / 4) * (1 / 4) = 3 / 8
  norm_num

theorem three_quarters_returns_five_eighths : (mixture threeQuarterLaw noisyChannel).mass true = 5 / 8 := by
  rw [binary_return_true_mass]
  change (1 / 4 : ℝ) + (3 / 4 - 1 / 4) * (3 / 4) = 5 / 8
  norm_num

theorem decode_noisy_return (prior : BinaryLaw) :
    2 * ((mixture prior noisyChannel).mass true - 1 / 4) = prior.mass true := by
  have decoded := binary_return_decode_true_mass prior noisyChannel noisy_channel_separates
  change ((mixture prior noisyChannel).mass true - 1 / 4) / (3 / 4 - 1 / 4) = prior.mass true at decoded
  calc
    _ = ((mixture prior noisyChannel).mass true - 1 / 4) / (3 / 4 - 1 / 4) := by ring
    _ = _ := decoded

theorem both_noisy_returns_decode :
    2 * ((mixture quarterLaw noisyChannel).mass true - 1 / 4) = 1 / 4 ∧
      2 * ((mixture threeQuarterLaw noisyChannel).mass true - 1 / 4) = 3 / 4 :=
  ⟨decode_noisy_return quarterLaw, decode_noisy_return threeQuarterLaw⟩

theorem noisy_return_halves_probability_gap (first second : BinaryLaw) :
    (mixture second noisyChannel).mass true - (mixture first noisyChannel).mass true =
      (1 / 2 : ℝ) * (second.mass true - first.mass true) := by
  rw [binary_return_true_mass second, binary_return_true_mass first]
  change (1 / 4 : ℝ) + (3 / 4 - 1 / 4) * second.mass true -
    (1 / 4 + (3 / 4 - 1 / 4) * first.mass true) = (1 / 2) * (second.mass true - first.mass true)
  ring

end VerifiedIdent.Examples.BinaryReturn
