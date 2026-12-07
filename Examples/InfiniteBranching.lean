import VerifiedIdent.Hierarchy.RelationalRounds

namespace VerifiedIdent.Examples.InfiniteBranching

open VerifiedIdent.Hierarchy

inductive State where
  | rootA
  | rootB
  | chain (length : Nat)
  | loop

inductive Moves : State → State → Prop where
  | rootAChain (length : Nat) : Moves .rootA (.chain length)
  | rootALoop : Moves .rootA .loop
  | rootBChain (length : Nat) : Moves .rootB (.chain length)
  | retreat (length : Nat) : Moves (.chain (length + 1)) (.chain length)
  | repeatLoop : Moves .loop .loop

def step (_ : Unit) (start finish : State) : Prop := Moves start finish

def observe (_ : State) : Unit := ()

private theorem chain_matches_loop_of_enough (depth length : Nat) (enough : depth ≤ length) :
    relationalRound step observe depth (.chain length) .loop := by
  induction depth generalizing length with
  | zero => rfl
  | succ depth ih =>
    cases length with
    | zero => omega
    | succ length =>
      have equalRound := ih length (Nat.le_of_succ_le_succ enough)
      refine ⟨rfl, ?_, ?_⟩
      · intro _ finish move
        cases move
        exact ⟨.loop, .repeatLoop, equalRound⟩
      · intro _ finish move
        cases move
        exact ⟨.chain length, .retreat length, (relationalRound step observe depth).symm' equalRound⟩

private theorem chain_separates_from_loop (length : Nat) :
    ¬ relationalRound step observe (length + 1) (.chain length) .loop := by
  induction length with
  | zero =>
    intro related
    obtain ⟨_, move, _⟩ := related.2.2 () .loop .repeatLoop
    cases move
  | succ length ih =>
    intro related
    obtain ⟨_, move, equalRound⟩ := related.2.1 () (.chain length) (.retreat length)
    cases move
    exact ih equalRound

theorem roots_agree_each_finite_round (depth : Nat) :
    relationalRound step observe depth .rootA .rootB := by
  cases depth with
  | zero => rfl
  | succ depth =>
    let previous := relationalRound step observe depth
    refine ⟨rfl, ?_, ?_⟩
    · intro _ finish move
      cases move with
      | rootAChain length => exact ⟨.chain length, .rootBChain length, previous.refl' _⟩
      | rootALoop =>
        exact ⟨.chain depth, .rootBChain depth,
          previous.symm' (chain_matches_loop_of_enough depth depth (Nat.le_refl _))⟩
    · intro _ finish move
      cases move with
      | rootBChain length => exact ⟨.chain length, .rootAChain length, previous.refl' _⟩

theorem branching_readout_separates_roots :
    branchingReadout step observe .rootA ≠ branchingReadout step observe .rootB := by
  intro equal
  obtain ⟨_, move, sameReadout⟩ :=
    (branching_readout_stable step observe () .rootA .rootB equal (branchingReadout step observe .loop)).mp
      ⟨.loop, .rootALoop, rfl⟩
  cases move with
  | rootBChain length =>
    exact chain_separates_from_loop length
      (branching_kernel_le_relational_round step observe (length + 1) sameReadout)

private theorem infinite_chain_successors (start : State) (hasChain : ∀ length, step () start (.chain length)) :
    Infinite {finish : State // step () start finish} := by
  refine Infinite.of_injective (fun length : Nat => ⟨State.chain length, hasChain length⟩) ?_
  intro first second equal
  exact State.chain.inj (congrArg Subtype.val equal)

theorem roots_have_infinite_successors :
    Infinite {finish : State // step () .rootA finish} ∧ Infinite {finish : State // step () .rootB finish} :=
  ⟨infinite_chain_successors .rootA Moves.rootAChain, infinite_chain_successors .rootB Moves.rootBChain⟩

theorem states_embed_in_nat : ∃ encode : State → Nat, Function.Injective encode := by
  let encode : State → Nat
    | .rootA => 0
    | .rootB => 1
    | .loop => 2
    | .chain length => length + 3
  refine ⟨encode, ?_⟩
  intro first second equal
  cases first <;> cases second <;> simp [encode] at equal ⊢
  omega

end VerifiedIdent.Examples.InfiniteBranching
