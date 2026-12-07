import VerifiedIdent.Causality.FiniteReturn

namespace VerifiedIdent.Examples.FiniteReturn

open VerifiedIdent.Causality VerifiedIdent.Entropy
open scoped BigOperators

abbrev Ternary := Fin 3
abbrev TernaryLaw := Distribution (Finset.univ : Finset Ternary)

private noncomputable def noisyMass (state outcome : Ternary) : ℝ :=
  if state = outcome then 2 / 3 else 1 / 6

private theorem noisy_mass_decomposition (state outcome : Ternary) :
    noisyMass state outcome = 1 / 6 + (if state = outcome then 1 / 2 else 0) := by
  by_cases same : state = outcome <;> norm_num [noisyMass, same]

noncomputable def noisyChannel (state : Ternary) : TernaryLaw where
  mass := noisyMass state
  nonnegative outcome _ := by
    unfold noisyMass
    split <;> norm_num
  normalized := by
    simp [noisy_mass_decomposition, Finset.sum_add_distrib, Fintype.card_fin]
    norm_num

theorem noisy_channel_diagonal (state : Ternary) : (noisyChannel state).mass state = 2 / 3 := by
  simp [noisyChannel, noisyMass]

theorem noisy_channel_off_diagonal {state outcome : Ternary} (different : state ≠ outcome) :
    (noisyChannel state).mass outcome = 1 / 6 := by
  simp [noisyChannel, noisyMass, different]

theorem noisy_channel_all_entries_positive (state outcome : Ternary) : 0 < (noisyChannel state).mass outcome := by
  change 0 < noisyMass state outcome
  unfold noisyMass
  split <;> norm_num

theorem noisy_channel_effect (variation : Ternary → ℝ) (outcome : Ternary) :
    finiteChannelEffect noisyChannel variation outcome =
      (∑ state, variation state) * (1 / 6) + variation outcome * (1 / 2) := by
  simp only [finiteChannelEffect, noisyChannel, noisy_mass_decomposition, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  simp [mul_ite]

theorem noisy_channel_halves_zero_sum_variation (variation : Ternary → ℝ)
    (zeroSum : (∑ state, variation state) = 0) (outcome : Ternary) :
    finiteChannelEffect noisyChannel variation outcome = variation outcome / 2 := by
  rw [noisy_channel_effect, zeroSum]
  ring

theorem noisy_ternary_return_injective : Function.Injective (fun prior : TernaryLaw => mixture prior noisyChannel) := by
  apply (finite_return_injective_iff noisyChannel).mpr
  intro variation zeroSum zeroEffect state
  have atState := zeroEffect state
  rw [noisy_channel_halves_zero_sum_variation variation zeroSum state] at atState
  linarith

theorem noisy_ternary_prior_recovery (prior : TernaryLaw) (outcome : Ternary) :
    prior.mass outcome = 2 * ((mixture prior noisyChannel).mass outcome - 1 / 6) := by
  change prior.mass outcome = 2 * (finiteChannelEffect noisyChannel prior.mass outcome - 1 / 6)
  rw [noisy_channel_effect, prior.normalized]
  ring

end VerifiedIdent.Examples.FiniteReturn
