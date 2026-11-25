import GCT.Time.Reparametrization

namespace GCT.Examples.ReparametrizationOrder

open GCT.Reparametrization

def boolEarlier (first second : Bool) : Prop := first = false ∧ second = true

theorem bijective_reversal_covers_but_reverses :
    Function.Bijective Bool.not ∧ CoversReadout Bool.not (pairedReadout id Bool.not) ∧
      ¬ PreservesEarlier Bool.not boolEarlier boolEarlier := by
  have involution (value : Bool) : Bool.not (Bool.not value) = value := by cases value <;> rfl
  have onto : Function.Surjective Bool.not := fun value => ⟨Bool.not value, involution value⟩
  have oneToOne : Function.Injective Bool.not := by
    intro first second same
    exact (involution first).symm.trans ((congrArg Bool.not same).trans (involution second))
  refine ⟨⟨oneToOne, onto⟩, covers_readout_of_surjective Bool.not _ onto, ?_⟩
  intro preserves
  have impossible : true = false := (preserves false true ⟨rfl, rfl⟩).1
  cases impossible

theorem strict_order_embedding_can_omit_a_pair :
    PreservesEarlier Nat.succ (fun first second => first < second) (fun first second => first < second) ∧
      (∀ first second : Nat, Nat.succ first < Nat.succ second → first < second) ∧
      ¬ CoversReadout Nat.succ (pairedReadout id (fun _ : Nat => false)) := by
  refine ⟨fun _ _ earlier => Nat.succ_lt_succ earlier, fun _ _ earlier => Nat.lt_of_succ_lt_succ earlier, ?_⟩
  intro covers
  obtain ⟨parameter, same⟩ := covers 0
  exact Nat.succ_ne_zero parameter (congrArg Prod.fst same)

def duplicateEarlier (first second : Bool × Bool) : Prop := boolEarlier first.1 second.1

theorem duplicate_earlier_is_strict :
    (∀ parameter, ¬ duplicateEarlier parameter parameter) ∧
      ∀ first middle last, duplicateEarlier first middle → duplicateEarlier middle last → duplicateEarlier first last := by
  constructor
  · intro parameter earlier
    have impossible : false = true := earlier.1.symm.trans earlier.2
    cases impossible
  · intro first middle last beforeMiddle afterMiddle
    exact ⟨beforeMiddle.1, afterMiddle.2⟩

theorem duplicate_parameters_preserve_and_reflect_earlier :
    Function.Surjective (Prod.fst : Bool × Bool → Bool) ∧
      ¬ Function.Injective (Prod.fst : Bool × Bool → Bool) ∧
      (∀ first second : Bool × Bool, duplicateEarlier first second ↔ boolEarlier first.1 second.1) ∧
      ¬ duplicateEarlier (false, false) (false, true) ∧ ¬ duplicateEarlier (false, true) (false, false) := by
  refine ⟨fun value => ⟨(value, false), rfl⟩, ?_, fun _ _ => Iff.rfl, ?_, ?_⟩
  · intro injective
    have same : ((false, false) : Bool × Bool) = (false, true) := injective rfl
    have impossible : false = true := congrArg Prod.snd same
    cases impossible
  · intro earlier
    have impossible : false = true := earlier.2
    cases impossible
  · intro earlier
    have impossible : false = true := earlier.2
    cases impossible

end GCT.Examples.ReparametrizationOrder
