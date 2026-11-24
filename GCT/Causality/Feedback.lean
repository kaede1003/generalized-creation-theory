namespace GCT.Causality

structure Loop (State : Type u) (Input : Type v) (Signal : Type w)
    (Command : Type x) (Output : Type y) where
  sense : State → Signal
  drive : Input → Signal → Command
  update : State → Command → State
  observe : State → Output

namespace Loop

def command (loop : Loop State Input Signal Command Output) (input : Input) (state : State) :
    Command :=
  loop.drive input (loop.sense state)

def step (loop : Loop State Input Signal Command Output) (input : Input) (state : State) :
    State :=
  loop.update state (loop.command input state)

def output (loop : Loop State Input Signal Command Output) (input : Input) (state : State) :
    Output :=
  loop.observe (loop.step input state)

theorem outputs_ne_iff_commands_ne (loop : Loop State Input Signal Command Output)
    (state : State)
    (updateSeparates : ∀ first second : Input, loop.step first state = loop.step second state →
      loop.command first state = loop.command second state)
    (observeSeparates : ∀ first second : Input, loop.output first state = loop.output second state →
      loop.step first state = loop.step second state)
    (first second : Input) :
    loop.output first state ≠ loop.output second state ↔
      loop.command first state ≠ loop.command second state := by
  constructor
  · intro outputsDiffer sameCommand
    exact outputsDiffer (congrArg (fun cmd => loop.observe (loop.update state cmd)) sameCommand)
  · intro commandsDiffer sameOutput
    exact commandsDiffer (updateSeparates first second (observeSeparates first second sameOutput))

end Loop

end GCT.Causality
