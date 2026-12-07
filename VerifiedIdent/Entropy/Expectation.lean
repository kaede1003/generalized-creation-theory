import VerifiedIdent.Entropy.Categorical

namespace VerifiedIdent.Entropy

open scoped BigOperators

noncomputable def expectation {Outcome : Type u} {outcomes : Finset Outcome}
    (distribution : Distribution outcomes) (quantity : Outcome → ℝ) : ℝ :=
  ∑ outcome ∈ outcomes, distribution.mass outcome * quantity outcome

theorem sum_weighted_mass_difference {Outcome : Type u} {outcomes : Finset Outcome}
    (first second : Distribution outcomes) (quantity : Outcome → ℝ) :
    (∑ outcome ∈ outcomes, (first.mass outcome - second.mass outcome) * quantity outcome) =
      expectation first quantity - expectation second quantity := by
  simp only [expectation, sub_mul, Finset.sum_sub_distrib]

theorem expectation_mixture {Cell : Type v} {Outcome : Type u}
    {cells : Finset Cell} {outcomes : Finset Outcome}
    (weights : Distribution cells) (conditional : Cell → Distribution outcomes) (quantity : Outcome → ℝ) :
    expectation (mixture weights conditional) quantity =
      expectation weights (fun cell => expectation (conditional cell) quantity) := by
  simp only [expectation, mixture, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end VerifiedIdent.Entropy
