import GCT.Entropy.Prediction

namespace GCT.Examples.Prediction

open GCT.Entropy

example :
    optimalErrors ([false, true].filter id) id +
      optimalErrors ([false, true].filter fun bit => !bit) id <
      optimalErrors [false, true] id := by
  decide

example :
    optimalErrors [false, true, true] id * [false, false, true, true].length <
      optimalErrors [false, false, true, true] id * [false, true, true].length := by
  decide

example :
    let sample := [(false, false), (false, true), (true, false)]
    optimalErrors (sample.filter Prod.fst) Prod.snd +
      optimalErrors (sample.filter fun state => !state.1) Prod.snd =
      optimalErrors sample Prod.snd := by
  dsimp only
  exact (refine_prediction _ Prod.snd Prod.fst).2.2 (Or.inl ⟨by decide, by decide⟩)

end GCT.Examples.Prediction
